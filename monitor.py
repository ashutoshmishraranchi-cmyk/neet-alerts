"""NEET UG notice monitor. Checks every page in sites.csv and sends new notices
to Telegram and, as a backup, to email through GitHub Issues.
Settings come from GitHub Secrets: TELEGRAM_TOKEN and TELEGRAM_CHAT_ID."""
import csv, hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from urllib.parse import parse_qsl, urlencode, urljoin, urlsplit

import requests
from bs4 import BeautifulSoup

STATE_FILE = "state.json"
IST = timezone(timedelta(hours=5, minutes=30))
REPORT_HOUR = 8          # daily report goes out on the first run after 8 am IST
FLOOD = 12               # more new items than this on one page = one summary alert
MAX_TRIES = 20           # how many runs to keep retrying a failed Telegram message
TELEGRAM = os.environ.get("TELEGRAM_API", "https://api.telegram.org")
GAP = float(os.environ.get("MESSAGE_GAP", "1.5"))
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/140.0 Safari/537.36")

MEDICAL = re.compile(
    r"neet|mbbs|\bbds\b|medical|dental|ugmac|\bug\b|under[\s-]?graduate|counsell?ing|"
    r"allot|merit list|seat matrix|stray|mop[\s-]?up|vacan(t|cy) seat|central pool|"
    r"choice fill|prospectus|domicile|admission", re.I)
VAGUE = re.compile(r"^(click here|here|view|download|open|read more|more|pdf|new|link|"
                   r"details?|accessible version.*|view\s*/?\s*download)?[\s.:»>()\d.kmb]*$", re.I)
NOISE = re.compile(r"visitors?\s*(count(er)?|number|no\.?)?\s*[:\-–]*\s*\d{2,}|\bhits?\s*(count|:)|(current|server)\s*(date|time)|"
                   r"last\s*(updated?|reviewed|modified)", re.I)      # counters and clocks, not notices
ALIAS = {"Jammu and Kashmir": "jammu|j&k|jkbopee|kashmir", "Karnataka": "karnataka|\\bkea\\b",
         "Uttarakhand": "uttarakhand|hnbumu", "Andaman and Nicobar Islands": "andaman|aniims"}
SKIP = re.compile(r"^(mailto:|tel:|whatsapp:|data:)", re.I)
SESSION = {"sid", "phpsessid", "jsessionid", "sessionid", "session", "_", "t", "ts", "ver", "v", "rand"}


def clean(s):
    return re.sub(r"\s+", " ", s or "").strip()


def key(s):
    return hashlib.sha1(s.encode()).hexdigest()[:14]


def norm_url(u):
    p = urlsplit(u)
    q = urlencode([(k, v) for k, v in parse_qsl(p.query) if k.lower() not in SESSION])
    path = re.sub(r";jsessionid=[^/?]*", "", p.path, flags=re.I).rstrip("/")
    return re.sub(r"^www\.", "", p.netloc.lower()) + path + ("?" + q if q else "")


# ---------- reading pages ----------
def by_request(url):
    r = requests.get(url, headers={"User-Agent": UA, "Accept-Language": "en-IN,en;q=0.9"},
                     timeout=(12, 30))
    if r.status_code >= 400:
        raise RuntimeError(f"site answered {r.status_code}")
    a = re.sub(r"^www\.", "", urlsplit(url).netloc)
    b = re.sub(r"^www\.", "", urlsplit(r.url).netloc)
    if a != b and not b.endswith((".gov.in", ".nic.in")) and not b.endswith("." + a):
        raise RuntimeError(f"address now leads to {b}")
    return r.content, r.url


def by_chrome(url):
    exe = os.environ.get("CHROME") or shutil.which("google-chrome") or shutil.which("chromium")
    if not exe:
        raise RuntimeError("Chrome not available")
    with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as d:
        args = [exe, "--headless=new", "--disable-gpu", f"--user-data-dir={d}",
                f"--user-agent={UA}", "--virtual-time-budget=12000", "--dump-dom", url]
        out = subprocess.run(args, capture_output=True, timeout=60).stdout
    if not out.strip() or b"main-frame-error" in out or b'class="neterror"' in out:
        raise RuntimeError("Chrome could not open it")
    return out, url


def read_items(html, base, read_text):
    """Return a list of (keys, title, link); an item is new only if none of its keys is known."""
    soup = BeautifulSoup(html, "html.parser")
    title = clean(soup.title.get_text()) if soup.title else ""
    if re.search(r"access denied|forbidden|just a moment|attention required|captcha", title, re.I):
        raise RuntimeError("site blocked the check")
    for t in soup(["script", "style", "noscript"]):
        t.decompose()
    items = {}
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if SKIP.match(href):
            continue
        text = clean(a.get_text(" ")) or clean(a.get("title"))
        if VAGUE.match(text):
            row = a.find_parent(["tr", "li"])
            text = clean(row.get_text(" "))[:300] if row else (clean(a.get("title")) or text)
        script = href.startswith("#") or href.lower().startswith("javascript")
        try:
            link = base if script else urljoin(base, href)
            if not link.startswith("http"):
                continue
            url_key = norm_url(link)
        except ValueError:
            continue
        if script:
            if len(text) < 12:
                continue
            k = key("text:" + text.lower())
        else:
            k = key("url:" + url_key)
            text = text or link.rsplit("/", 1)[-1]
        items.setdefault(k, (k, text[:300], link))
        # the same address re-used for a new, clearly titled notice
        if not script and len(text) >= 25 and MEDICAL.search(text) and not NOISE.search(text):
            k2 = key("both:" + url_key + text.lower())
            items.setdefault(k2, (k2, text[:300], link))
    if read_text:
        for el in soup.find_all(["li", "tr", "p", "marquee", "h2", "h3", "h4", "h5", "td", "span", "div"]):
            if el.find(["li", "tr", "p", "div", "table", "a"]):
                continue
            text = clean(el.get_text(" "))
            if 20 <= len(text) <= 400 and MEDICAL.search(text) and not NOISE.search(text):
                k = key("text:" + text.lower())
                items.setdefault(k, (k, text[:300], base))
    return list(items.values())


def read_news(site):
    """Recent headlines about one state, for states whose official site cannot be opened."""
    r = requests.get(site["url"], headers={"User-Agent": UA}, timeout=(12, 30))
    if r.status_code >= 400:
        raise RuntimeError(f"news search answered {r.status_code}")
    about = re.compile(ALIAS.get(site["state"], re.escape(site["state"])), re.I)
    limit, out = datetime.now(timezone.utc) - timedelta(days=4), []
    for it in ET.fromstring(r.content).iter("item"):
        t, link = clean(it.findtext("title")), clean(it.findtext("link"))
        try:
            when = parsedate_to_datetime(it.findtext("pubDate"))
        except (TypeError, ValueError):
            continue
        if when.tzinfo is None:
            when = when.replace(tzinfo=timezone.utc)
        pg_only = re.search(r"\bPG\b|NExT|\bMDS\b", t) and not re.search(r"\bUG\b|MBBS", t)
        if when >= limit and link.startswith("http") and about.search(t) and \
                re.search(r"neet|mbbs|medical|counsell?ing", t, re.I) and not pg_only:
            out.append((key("text:" + t.lower()), t[:300], link))
    return out


def check(site):
    if "/rss/" in site["url"]:
        try:
            return read_news(site), None
        except Exception as e:
            return [], "news search failed: " + (str(e)[:60] if isinstance(e, RuntimeError) else type(e).__name__)
    errors, best = [], []
    for reader in (by_request, by_chrome):
        try:
            html, base = reader(site["url"])
            got = read_items(html, base, site["read_text"] == "yes")
            if len(got) > len(best):
                best = got
            if len(best) >= 5:
                break
        except requests.exceptions.SSLError:
            errors.append("security certificate problem")
        except requests.exceptions.Timeout:
            errors.append("no reply in time")
        except requests.exceptions.RequestException:
            errors.append("could not connect")
        except subprocess.TimeoutExpired:
            errors.append("Chrome: no reply in time")
        except Exception as e:
            errors.append(str(e)[:80])
    if best:
        return best, None
    return [], "; ".join(errors) or "opened, but no notices could be read"


# ---------- sending ----------
def tg_call(token, method, data):
    """Return (ok, result). Never prints the error itself: it would contain the token."""
    try:
        r = requests.post(f"{TELEGRAM}/bot{token}/{method}", json=data, timeout=30)
        if r.status_code == 200 and r.json().get("ok"):
            return True, r.json()["result"]
        hint = {401: "the token is wrong", 404: "the token is wrong",
                403: "press Start in your bot's chat", 400: "check TELEGRAM_CHAT_ID",
                429: "too many messages, will retry"}.get(r.status_code, "will retry")
        print(f"Telegram: refused (code {r.status_code}), {hint}")
    except (requests.RequestException, ValueError) as e:
        print("Telegram: failed,", type(e).__name__)
    return False, None


def telegram(text):
    token = os.environ.get("TELEGRAM_TOKEN", "").strip()
    chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat:
        return False
    ok, _ = tg_call(token, "sendMessage", {"chat_id": chat, "text": text,
                                           "link_preview_options": {"is_disabled": True}})
    if ok:
        print("Telegram: delivered")
    return ok


def telegram_setup():
    """Token saved but no chat ID yet: privately tell whoever pressed Start what their ID is."""
    token = os.environ.get("TELEGRAM_TOKEN", "").strip()
    if not token:
        print("Telegram not set up: TELEGRAM_TOKEN is missing")
        return
    if os.environ.get("TELEGRAM_CHAT_ID", "").strip():
        return
    ok, updates = tg_call(token, "getUpdates", {})
    chats = {u["message"]["chat"]["id"] for u in updates or []
             if u.get("message", {}).get("chat", {}).get("type") == "private"}
    for c in chats:
        tg_call(token, "sendMessage", {"chat_id": c, "text":
                f"Your chat ID is {c}\n\nSave this number in GitHub Secrets as TELEGRAM_CHAT_ID, "
                "then run the workflow again."})
    if ok:
        print("Telegram: chat ID sent to you in Telegram" if chats else
              "Telegram: open your bot, press Start, then run the workflow again")


def github(method, path, body):
    repo, token = os.environ.get("GITHUB_REPOSITORY"), os.environ.get("GITHUB_TOKEN")
    if not repo or not token:
        return None
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    try:
        r = requests.request(method, f"{api}/repos/{repo}/{path}", json=body, timeout=30,
                             headers={"Authorization": f"Bearer {token}",
                                      "Accept": "application/vnd.github+json"})
        if r.status_code < 300:
            return r.json()
        print("GitHub email backup refused, code", r.status_code)
    except requests.RequestException as e:
        print("GitHub email backup failed,", type(e).__name__)
    return None


def safe(s):
    return re.sub(r"([\[\]<>*_`|#])", r"\\\1", s).replace("@", "@\u200b")


def owner():
    return "@" + os.environ.get("GITHUB_REPOSITORY_OWNER", "owner")


def messages(site, new):
    head = f"🔔 {site['state']} – {site['authority']}\n"
    if len(new) > FLOOD:
        lines = "\n".join("• " + t[:110] for _, t, _ in new[:4])
        return [f"{head}{len(new)} new items at once (the page may have been redesigned). "
                f"First few:\n{lines}\n\nPlease open: {site['url']}"]
    out, cur = [], head
    for _, t, link in new:
        block = f"\n• {t[:200]}\n{link}\n"
        if len(cur) + len(block) > 3500 and cur != head:
            out.append(cur)
            cur = head
        cur += block
    return out + [cur]


# ---------- one run ----------
def main():
    with open("sites.csv", encoding="utf-8-sig", newline="") as f:
        sites = [{k: (v or "").strip() for k, v in row.items() if k} for row in csv.DictReader(f)]
    state = {"seen": {}, "queue": [], "filtered": [], "status": {}, "last_report": "", "report_issue": None}
    first = not os.path.exists(STATE_FILE)
    if not first:
        with open(STATE_FILE, encoding="utf-8") as f:
            state.update(json.load(f))
    now = datetime.now(IST)

    with ThreadPoolExecutor(6) as pool:
        results = list(pool.map(check, sites))

    alerts, total = [], 0
    for site, (items, err) in zip(sites, results):
        url, name = site["url"], f"{site['state']} – {site['authority']}"
        if err:
            old = state["status"].get(url)
            state["status"][url] = {"since": old["since"] if old else now.strftime("%d %b %H:%M"), "why": err}
            print("NOT READ ", name, "|", err)
            continue
        state["status"].pop(url, None)
        print("ok       ", name, "|", len(items), "items")
        known = state["seen"].get(url)
        keys = [k for k, _, _ in items]
        if known is None:                      # first successful visit: learn, don't alert
            state["seen"][url] = keys
            continue
        kset, new, told = set(known), [], set()
        for k, t, link in items:
            if k in kset:
                continue
            state["seen"][url].append(k)
            if (t, link) in told:
                continue
            told.add((t, link))
            if site["alerts"] == "medical" and not MEDICAL.search(t + " " + link):
                state["filtered"].append([name, t[:160], link])
            else:
                new.append((k, t, link))
        if new:
            total += len(new)
            alerts.append((site, new))
            state["queue"] += [{"text": m, "tries": 0} for m in messages(site, new)]

    if alerts:
        body = [f"{owner()} new notices found on {now:%d %b %Y, %I:%M %p} IST\n"]
        for site, new in alerts:
            body.append(f"\n### {safe(site['state'])} – {safe(site['authority'])}\nSource page: {site['url']}\n")
            body += [f"- {safe(t)}\n  {link}" for _, t, link in new[:40]]
        names = ", ".join(dict.fromkeys(s["state"] for s, _ in alerts))
        github("POST", "issues", {"title": f"NEET alert: {names}"[:200], "body": "\n".join(body)[:60000]})

    bad = [s for s in sites if s["url"] in state["status"]]
    today = now.strftime("%Y-%m-%d")
    manual = os.environ.get("GITHUB_EVENT_NAME") == "workflow_dispatch"
    if first or manual or (now.hour >= REPORT_HOUR and state["last_report"] != today):
        good = len(sites) - len(bad)
        text = f"✅ NEET alert agent is running ({now:%d %b, %I:%M %p})\nPages read: {good} of {len(sites)}"
        if bad:
            text += "\n⚠️ Could NOT read, please check yourself: " + "; ".join(
                f"{s['state']} ({s['authority'][:30]})" for s in bad)
        state["queue"].append({"text": text[:3500], "tries": 0})
        body = [f"{owner()} daily report, {now:%d %b %Y, %I:%M %p} IST", f"\nPages read: {good} of {len(sites)}"]
        body += [f"- **{safe(s['state'])} – {safe(s['authority'])}** {s['url']}  \n  "
                 f"{safe(state['status'][s['url']]['why'])} (since {state['status'][s['url']]['since']})" for s in bad]
        if state["filtered"]:
            body.append("\nNew links that did not look medical (not sent to Telegram):")
            body += [f"- {safe(n)}: {safe(t)} {l}" for n, t, l in state["filtered"][:150]]
        body = "\n".join(body)[:60000]
        num = state["report_issue"]
        done = num and github("POST", f"issues/{num}/comments", {"body": body})
        if not done:
            done = github("POST", "issues", {"title": "NEET agent: daily reports", "body": body})
            if done:
                state["report_issue"] = done["number"]
        if done:
            state["filtered"] = []
        state["last_report"] = today

    telegram_setup()
    waiting, down = [], False
    for m in state["queue"]:
        if down or not telegram(m["text"]):
            down = True                        # stop here, keep the rest for the next run
            m["tries"] += 1
            if m["tries"] < MAX_TRIES:
                waiting.append(m)
        else:
            time.sleep(GAP)
    state["queue"] = waiting
    state["filtered"] = state["filtered"][-300:]

    with open(STATE_FILE + ".tmp", "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=0)
    os.replace(STATE_FILE + ".tmp", STATE_FILE)
    print(f"\n{len(sites) - len(bad)} of {len(sites)} pages read, {total} new notices, "
          f"{len(waiting)} Telegram messages waiting")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
