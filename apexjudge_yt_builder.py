#!/usr/bin/env python3
"""
ApexJudge (경기판단 챌린지) 유튜브 자동 영상 생성기 v5.4 (NBA 심층 수치 분석 · SunHi 단일 보이스)
- v4.5 최신 수식·지표 동기화:
  1) NBA·축구 AI 다득점 패턴 / 저득점 패턴 배지(ou_pattern) 슬라이드·나레이션 전면 반영
  2) NBA 45~55% 박빙 경계 구간의 최근 10경기(L10) 모멘텀 흐름 자동 강조 (내부 가중치 비공개 원칙 준수)
  3) 누락되었던 render_outro_slide(라이트 에디토리얼 아웃트로) 복구 및 중복 헬퍼 정리
- 고대비 브랜디드 썸네일 + 1.0초 모션 그래픽(24fps) + 9:16 쇼츠 자동 동시 생성
- 금전 거래·사행성 표현 완전 배제 (100% 무료 순수 스포츠 데이터 분석)
"""

import argparse
import asyncio
import base64
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unicodedata
import urllib.request
from datetime import datetime, timezone, timedelta
from io import BytesIO

from PIL import Image, ImageDraw, ImageFont, ImageFilter

KST = timezone(timedelta(hours=9))

API_URLS = {
    "nba": "https://apexjudge.com/api/nba/matches",
    "soccer": "https://apexjudge.com/api/soccer/matches",
}
NBA_API = API_URLS["nba"]
SOCCER_API = API_URLS["soccer"]
STANDINGS_API = "https://apexjudge.com/api/standings"
CHROME_UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"

NBA_KO = {
    "Atlanta Hawks": "애틀랜타", "Boston Celtics": "보스턴", "Brooklyn Nets": "브루클린",
    "Charlotte Hornets": "샬럿", "Chicago Bulls": "시카고", "Cleveland Cavaliers": "클리블랜드",
    "Dallas Mavericks": "댈러스", "Denver Nuggets": "덴버", "Detroit Pistons": "디트로이트",
    "Golden State Warriors": "골든스테이트", "Houston Rockets": "휴스턴", "Indiana Pacers": "인디애나",
    "LA Clippers": "LA 클리퍼스", "Los Angeles Clippers": "LA 클리퍼스", "Los Angeles Lakers": "LA 레이커스",
    "Memphis Grizzlies": "멤피스", "Miami Heat": "마이애미", "Milwaukee Bucks": "밀워키",
    "Minnesota Timberwolves": "미네소타", "New Orleans Pelicans": "뉴올리언스", "New York Knicks": "뉴욕 닉스",
    "Oklahoma City Thunder": "오클라호마시티", "Orlando Magic": "올랜도", "Philadelphia 76ers": "필라델피아",
    "Phoenix Suns": "피닉스", "Portland Trail Blazers": "포틀랜드", "Sacramento Kings": "새크라멘토",
    "San Antonio Spurs": "샌안토니오", "Toronto Raptors": "토론토", "Utah Jazz": "유타",
    "Washington Wizards": "워싱턴",
}

ORDINALS_KO = ["첫 번째", "두 번째", "세 번째", "네 번째", "다섯 번째"]
COUNTS_KO = {1: "한", 2: "두", 3: "세", 4: "네", 5: "다섯"}

# 고대비 다크 스포츠 방송 팔레트
BG_TOP = (10, 17, 34)
BG_BOT = (17, 27, 50)
CARD_DARK = (21, 33, 58)
CARD_SUB = (28, 43, 74)
CARD_BORDER = (51, 74, 118)
WHITE = (248, 250, 252)
MUTED = (156, 175, 206)
SUB_TXT = (196, 211, 232)

BLUE = (56, 189, 248)        # 밝은 스카이/시안 (축구 메인)
BLUE_DEEP = (37, 99, 235)
ORANGE = (251, 146, 60)      # NBA 메인
ORANGE_DEEP = (234, 88, 12)
YELLOW = (253, 224, 71)      # 시선 집중 훅 옐로
EMERALD = (52, 211, 153)     # 홈/강점/반등
ROSE = (251, 113, 133)       # 원정/경고/거품
RED_BG = (88, 38, 48)
AMBER_BG = (86, 52, 24)
EMERALD_BG = (14, 68, 58)
BLUE_BG = (26, 54, 108)
CORAL_BORDER = (244, 132, 146)
AMBER_BORDER = (245, 178, 72)


def has_batchim(word):
    w = str(word or "").strip()
    if not w:
        return False
    c = ord(w[-1])
    if 0xAC00 <= c <= 0xD7A3:
        return (c - 0xAC00) % 28 != 0
    return False


def wa_gwa(w):
    if not w:
        return w
    c = w[-1]
    if "가" <= c <= "힣":
        return w + ("과" if (ord(c) - 0xAC00) % 28 != 0 else "와")
    return w + "와"


def i_ga(word):
    return f"{word}이" if has_batchim(word) else f"{word}가"


def eun_neun(word):
    return f"{word}은" if has_batchim(word) else f"{word}는"


def _parse_l10_wins(val):
    m = re.match(r"^\s*(\d+)\s*[-–]\s*(\d+)\s*$", str(val or ""))
    return int(m.group(1)) if m else None


def tts_clean(text):
    t = str(text or "")
    # 구단 약어 발음 교정 (한 글자씩 또렷하게)
    t = re.sub(r"(?<![A-Za-z])AS\s+", "에이 에스 ", t)
    t = re.sub(r"(?<![A-Za-z])AC\s+", "에이 씨 ", t)
    t = re.sub(r"(?<![A-Za-z])AT\s+", "아틀레티코 ", t)
    t = re.sub(r"(?<![A-Za-z])RB\s+", "아르 베 ", t)
    t = re.sub(r"(?<![A-Za-z])SC\s+", "에스 씨 ", t)
    t = re.sub(r"(?<![A-Za-z])SS\s+", "에스 에스 ", t)
    t = re.sub(r"(?<![A-Za-z])RC\s+", "아르 세 ", t)
    t = re.sub(r"(?<![A-Za-z])CD\s+", "세 데 ", t)
    t = re.sub(r"(?<![A-Za-z])OGC\s+", "오 제 세 ", t)
    t = re.sub(r"(?<![A-Za-z])PSG(?![A-Za-z])", "파리 생제르맹", t)
    t = re.sub(r"(?<![A-Za-z])LA\s+", "엘에이 ", t)
    t = re.sub(r"(?<![A-Za-z])OKC(?![A-Za-z])", "오클라호마시티", t)
    t = re.sub(r"\bUtd\b", "유나이티드", t, flags=re.I)
    t = re.sub(r"\bFC\b", "", t, flags=re.I)
    t = re.sub(r"\bCF\b", "", t, flags=re.I)
    # 휴식시간 표기 교정 (68h -> 68시간)
    t = re.sub(r"(\d+)\s*h(?![A-Za-z])", r"\1시간", t)
    t = t.replace("18대 핵심 지표", "열여덟 개 핵심 지표").replace("18대 AI 퀀트 지표", "열여덟 개 에이아이 퀀트 지표")
    t = t.replace("18대 지표", "열여덟 개 핵심 지표").replace("18대", "열여덟 개")
    t = t.replace("리그 30팀 순위", "리그 전체 삼십 개 팀 순위").replace("30팀 리그 순위", "삼십 개 팀 리그 순위")
    t = t.replace("30팀 순효율 순위", "삼십 개 팀 순효율 순위").replace("30팀 순위", "삼십 개 팀 순위").replace("30팀", "삼십 개 팀")
    t = t.replace("NBA", "엔비에이").replace("EPL", "이피엘").replace("UCL", "챔피언스리그")
    t = re.sub(r"(?<![A-Za-z])AI(?![A-Za-z])", "에이아이", t)
    t = re.sub(r"(?<![A-Za-z])Elo(?![A-Za-z])", "엘로", t, flags=re.I)
    t = t.replace("xGA", "기대실점").replace("xG", "기대득점").replace("xPTS", "기대승점").replace("xPts", "기대승점").replace("PSxG", "골키퍼 선방 마진")
    t = t.replace("eFG%", "실효 야투율").replace("3P%", "3점 성공률").replace("OPP", "상대 허용")
    t = t.replace("%p", "퍼센트포인트").replace("%", "퍼센트")
    # 숫자·퍼센트 사이 어색한 '대' 발음 제거 -> 쉼표 휴지로 자연스럽게 연결
    t = re.sub(r"(퍼센트|점|개|골|\d)\s*대\s*(원정|홈|득점|실점|\d)", r"\1, \2", t)
    _d_map = {"0": "영", "1": "일", "2": "이", "3": "삼", "4": "사", "5": "오", "6": "육", "7": "칠", "8": "팔", "9": "구"}
    def _sino_int(s):
        n = int(s)
        if n == 0:
            return "영"
        if n < 10:
            return _d_map[str(n)]
        if n < 100:
            tens, ones = divmod(n, 10)
            return ("" if tens == 1 else _d_map[str(tens)]) + "십" + ("" if ones == 0 else _d_map[str(ones)])
        return s
    t = re.sub(r"(?<!\d)100\.(\d)(?!\d)", lambda m: f"백 점 {_d_map[m.group(1)]}", t)
    def _fix_dec_gae(m):
        ip, fp = m.group(1), m.group(2)
        fp_ko = "".join(_d_map.get(ch, ch) for ch in fp)
        return f"{_sino_int(ip)}점{fp_ko} 개"
    t = re.sub(r"(?<!\d)(\d{1,2})\.(\d{1,2})\s*개", _fix_dec_gae, t)
    return re.sub(r"\s+", " ", t).strip()


def format_date_ko(date_str):
    parts = str(date_str).split("-")
    if len(parts) == 3:
        return f"{int(parts[1])}월 {int(parts[2])}일"
    return str(date_str)


def find_korean_fonts():
    bold_candidates = [
        "/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/noto-cjk/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/truetype/noto/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/truetype/nanum/NanumGothicBold.ttf",
        "C:/Windows/Fonts/malgunbd.ttf",
    ]
    reg_candidates = [
        "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
        "/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc",
        "/usr/share/fonts/truetype/noto/NotoSansCJK-Regular.ttc",
        "/usr/share/fonts/truetype/nanum/NanumGothic.ttf",
        "C:/Windows/Fonts/malgun.ttf",
    ]
    fb = next((p for p in bold_candidates if os.path.exists(p)), None)
    fr = next((p for p in reg_candidates if os.path.exists(p)), fb)
    if not fb:
        try:
            out = subprocess.check_output(["fc-list", ":lang=ko", "file"], text=True)
            paths = [l.split(":")[0].strip() for l in out.splitlines() if l.strip()]
            fb = next((p for p in paths if "Bold" in p or "bold" in p), paths[0] if paths else None)
            fr = next((p for p in paths if "Regular" in p or "Medium" in p), fb)
        except Exception:
            pass
    return fb, fr


FONT_BOLD, FONT_REG = find_korean_fonts()


def fnt(size, bold=True):
    p = FONT_BOLD if bold else FONT_REG
    return ImageFont.truetype(p, size) if p else ImageFont.load_default()


def fetch_json(url, timeout=25):
    req = urllib.request.Request(url, headers={"User-Agent": CHROME_UA})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))


_SOCCER_LOGO_CACHE = {}
_LOGO_STATS = {"real": 0, "fallback": 0, "failed_keys": []}

# 주요 유럽 구단 ESPN 로고 ID 정적 폴백 (API 일시 장애 대비)
STATIC_SOCCER_ESPN_IDS = {
    # EPL & Championship
    "arsenal": 359, "aston villa": 362, "bournemouth": 349, "brentford": 337,
    "brighton": 331, "brighton & hove albion": 331, "burnley": 379, "chelsea": 363,
    "crystal palace": 384, "everton": 368, "fulham": 370, "ipswich": 373,
    "ipswich town": 373, "leeds": 357, "leeds united": 357, "leicester": 375,
    "leicester city": 375, "liverpool": 364, "luton": 301, "manchester city": 382,
    "man city": 382, "manchester united": 360, "man utd": 360, "newcastle": 361,
    "newcastle united": 361, "nottingham forest": 393, "sheffield united": 398,
    "southampton": 376, "sunderland": 366, "tottenham": 367, "tottenham hotspur": 367,
    "spurs": 367, "west ham": 371, "west ham united": 371, "wolves": 380,
    "wolverhampton": 380, "wolverhampton wanderers": 380, "coventry": 388,
    "coventry city": 388, "middlesbrough": 369, "norwich": 381, "watford": 395,
    "west brom": 383, "blackburn": 365, "bristol city": 333, "hull city": 306,
    "millwall": 391, "preston": 394, "qpr": 334, "sheffield wednesday": 399,
    "stoke city": 336, "swansea": 318, "cardiff": 347, "derby": 374, "portsmouth": 385,
    "oxford united": 311, "plymouth": 307, "birmingham": 392, "charlton": 372,
    # La Liga
    "alaves": 96, "deportivo alaves": 96, "athletic bilbao": 93, "athletic club": 93,
    "atletico madrid": 1068, "atletico": 1068, "barcelona": 83, "celta vigo": 85,
    "celta": 85, "elche": 3751, "espanyol": 88, "getafe": 2922, "girona": 9812,
    "granada": 3747, "las palmas": 98, "leganes": 17534, "levante": 1538,
    "mallorca": 84, "osasuna": 97, "rayo vallecano": 101, "rayo": 101,
    "real betis": 244, "betis": 244, "real madrid": 86, "real oviedo": 92,
    "real sociedad": 89, "sociedad": 89, "real valladolid": 95, "valladolid": 95,
    "sevilla": 243, "valencia": 94, "villarreal": 102,
    # Serie A
    "ac milan": 103, "milan": 103, "atalanta": 105, "bologna": 107,
    "cagliari": 2925, "como": 2572, "cremonese": 4050, "empoli": 2574,
    "fiorentina": 109, "frosinone": 3240, "genoa": 3263, "hellas verona": 119,
    "verona": 119, "inter": 110, "inter milan": 110, "internazionale": 110,
    "juventus": 111, "lazio": 112, "lecce": 113, "monza": 4007, "napoli": 114,
    "parma": 115, "pisa": 3956, "roma": 104, "as roma": 104, "salernitana": 3245,
    "sampdoria": 2734, "sassuolo": 3997, "spezia": 4056, "torino": 239,
    "udinese": 118, "venezia": 3242, "bari": 3229, "palermo": 2923, "brescia": 108,
    # Bundesliga
    "augsburg": 3841, "bayer leverkusen": 131, "leverkusen": 131,
    "bayern munich": 132, "bayern": 132, "bochum": 121, "borussia dortmund": 124,
    "dortmund": 124, "borussia monchengladbach": 268, "monchengladbach": 268,
    "gladbach": 268, "eintracht frankfurt": 125, "frankfurt": 125, "freiburg": 126,
    "hamburger sv": 127, "hamburg": 127, "heidenheim": 6418, "hoffenheim": 7911,
    "holstein kiel": 7884, "koln": 122, "cologne": 122, "mainz": 2950,
    "mainz 05": 2950, "rb leipzig": 11420, "leipzig": 11420, "st pauli": 270,
    "st. pauli": 270, "stuttgart": 134, "vfb stuttgart": 134, "union berlin": 598,
    "werder bremen": 137, "bremen": 137, "wolfsburg": 138,
    # Ligue 1
    "angers": 7868, "auxerre": 172, "brest": 6997, "stade brestois": 6997,
    "le havre": 3236, "lens": 175, "rc lens": 175, "lille": 166, "lorient": 273,
    "lyon": 167, "olympique lyonnais": 167, "marseille": 176, "olympique marseille": 176,
    "metz": 177, "monaco": 174, "as monaco": 174, "montpellier": 274,
    "nantes": 165, "nice": 2502, "ogc nice": 2502, "paris fc": 6851,
    "paris saint-germain": 160, "paris saint germain": 160, "psg": 160,
    "reims": 3243, "rennes": 169, "stade rennais": 169, "saint-etienne": 178,
    "strasbourg": 180, "toulouse": 179, "troyes": 170, "estac troyes": 170, "clermont": 3171, "bordeaux": 159, "caen": 3172, "guingamp": 164, "amiens": 3234, "ajaccio": 3169, "bastia": 161, "grenoble": 3233, "rodez": 19538, "laval": 3237, "dunkerque": 18604, "pau": 19537,
    # Other UCL/UEL
    "ajax": 139, "psv": 148, "psv eindhoven": 148, "feyenoord": 142,
    "benfica": 1929, "porto": 437, "sporting cp": 2250, "sporting lisbon": 2250,
    "celtic": 256, "rangers": 257, "club brugge": 570, "galatasaray": 432,
    "fenerbahce": 436, "shakhtar donetsk": 493, "red bull salzburg": 2790,
    "salzburg": 2790, "olympiacos": 435, "slavia prague": 442, "sparta prague": 443,
}


def _strip_accents(s):
    if not s:
        return ""
    nk = unicodedata.normalize("NFKD", str(s))
    return "".join(ch for ch in nk if not unicodedata.combining(ch))


def _norm_team_key(s):
    t = _strip_accents(s).lower().strip()
    t = t.replace("&", " and ").replace("-", " ").replace(".", " ")
    t = re.sub(r"[^a-z0-9\s]", " ", t)
    t = re.sub(r"\b(fc|cf|sc|ac|afc|bc|sv|tsg|vfb|vfl|rc|cd|ud|sd|as|ss|ssc|us|ogc|rcd|ca|de|club|deportivo|balompie|calcio|hotspur|wanderers|albion|hove|estac|stade|olympique|real)\b", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def _clean_ui_text(s):
    """PIL 폰트에서 두부(□)로 깨지는 이모지 기호를 깔끔히 제거"""
    t = str(s or "")
    for ch in ("⚡", "🚨", "⚠️", "⚠", "🔥", "🧊", "★", "▶", "👉", "▼", "●", "▲", "🔴", "🟢", "🟡", "🔵", "🟠"):
        t = t.replace(ch, "")
    return re.sub(r"\s+", " ", t).strip()


_LIVE_SEARCH_CACHE = {}


def _search_live_soccer_logo(query_name):
    """4단계 실시간 자가 치유 엠블럼 검색: ESPN 공용 검색 API -> TheSportsDB 무료 API"""
    q = str(query_name or "").strip()
    if not q:
        return None
    ck = q.lower()
    if ck in _LIVE_SEARCH_CACHE:
        return _LIVE_SEARCH_CACHE[ck]
    import urllib.parse
    q_enc = urllib.parse.quote(q)
    # 4-A) ESPN Common Search API
    try:
        u = f"https://site.web.api.espn.com/apis/common/v3/search?query={q_enc}&limit=5&type=team"
        d = fetch_json(u, timeout=8)
        for item in (d.get("items") or []):
            if str(item.get("sport", "")).lower() not in ("soccer", ""):
                continue
            tid = item.get("id")
            if tid:
                logo_u = f"https://a.espncdn.com/i/teamlogos/soccer/500/{tid}.png"
                _LIVE_SEARCH_CACHE[ck] = logo_u
                print(f"[LOGO] ESPN live search healed: {q} -> {logo_u}")
                return logo_u
            img_u = item.get("image")
            if img_u and str(img_u).startswith("http"):
                _LIVE_SEARCH_CACHE[ck] = img_u
                print(f"[LOGO] ESPN live search healed: {q} -> {img_u}")
                return img_u
    except Exception:
        pass
    # 4-B) TheSportsDB Free API
    try:
        u = f"https://www.thesportsdb.com/api/v1/json/3/searchteams.php?t={q_enc}"
        d = fetch_json(u, timeout=8)
        for tm in (d.get("teams") or []):
            if str(tm.get("strSport", "")).lower() != "soccer":
                continue
            badge = tm.get("strBadge") or tm.get("strTeamBadge") or ""
            if badge and str(badge).startswith("http"):
                _LIVE_SEARCH_CACHE[ck] = badge
                print(f"[LOGO] TheSportsDB healed: {q} -> {badge}")
                return badge
    except Exception:
        pass
    _LIVE_SEARCH_CACHE[ck] = None
    return None


def _load_espn_soccer_logos():
    global _SOCCER_LOGO_CACHE
    if _SOCCER_LOGO_CACHE:
        return _SOCCER_LOGO_CACHE

    # 1) ApexJudge 공식 /api/standings (웹사이트와 100% 동일한 ESPN 엠블럼 소스)
    try:
        st_data = fetch_json(STANDINGS_API, timeout=12)
        for entry in (st_data.get("standings") or []):
            u = entry.get("logo") or ""
            if not u:
                continue
            for nm in (entry.get("names") or []):
                if nm:
                    low = _strip_accents(nm).lower().strip()
                    _SOCCER_LOGO_CACHE[low] = u
                    nk = _norm_team_key(nm)
                    if nk:
                        _SOCCER_LOGO_CACHE[nk] = u
    except Exception as e:
        print(f"[LOGO] standings fetch warn: {e}")

    # 2) 직접 ESPN API (2부 리그·컵 대회 포함 16개 리그)
    leagues = (
        "eng.1", "eng.2", "esp.1", "esp.2", "ita.1", "ita.2",
        "ger.1", "ger.2", "fra.1", "fra.2", "ned.1", "por.1",
        "bel.1", "sco.1", "uefa.champions", "uefa.europa",
    )
    for lg in leagues:
        try:
            d = fetch_json(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{lg}/teams?limit=50", timeout=8)
            for sp in d.get("sports", []):
                for l in sp.get("leagues", []):
                    for t in l.get("teams", []):
                        tm = t.get("team", {})
                        logos = tm.get("logos") or []
                        u = logos[0].get("href") if logos else (f"https://a.espncdn.com/i/teamlogos/soccer/500/{tm.get('id')}.png" if tm.get("id") else "")
                        if not u:
                            continue
                        for nm in (tm.get("displayName"), tm.get("shortDisplayName"), tm.get("name"), tm.get("location")):
                            if nm:
                                low = _strip_accents(nm).lower().strip()
                                _SOCCER_LOGO_CACHE.setdefault(low, u)
                                nk = _norm_team_key(nm)
                                if nk:
                                    _SOCCER_LOGO_CACHE.setdefault(nk, u)
        except Exception:
            pass

    # 3) 정적 주요 구단 ESPN ID 맵 병합
    for k, tid in STATIC_SOCCER_ESPN_IDS.items():
        u = f"https://a.espncdn.com/i/teamlogos/soccer/500/{tid}.png"
        _SOCCER_LOGO_CACHE.setdefault(k, u)
        nk = _norm_team_key(k)
        if nk:
            _SOCCER_LOGO_CACHE.setdefault(nk, u)

    print(f"[LOGO] soccer emblem index ready: {len(_SOCCER_LOGO_CACHE)} keys")
    return _SOCCER_LOGO_CACHE


def _resolve_soccer_logo_url(en_name):
    if not en_name:
        return None
    lmap = _load_espn_soccer_logos()
    low = _strip_accents(en_name).lower().strip()
    if low in lmap:
        return lmap[low]
    norm = _norm_team_key(en_name)
    if norm and norm in lmap:
        return lmap[norm]
    # 정적 테이블 우선 단어 매칭
    for k, tid in STATIC_SOCCER_ESPN_IDS.items():
        if norm and (norm == k or (len(k) >= 4 and k in norm) or (len(norm) >= 4 and norm in k)):
            return f"https://a.espncdn.com/i/teamlogos/soccer/500/{tid}.png"
    for k, v in lmap.items():
        if norm and len(norm) >= 4 and (norm in k or (len(k) >= 4 and k in norm)):
            return v
    toks = [w for w in norm.split() if len(w) >= 4]
    for w in toks:
        for k, v in lmap.items():
            if re.search(rf"\b{re.escape(w)}\b", k):
                return v
    # 4) 실시간 검색 API 자가 치유
    healed = _search_live_soccer_logo(en_name)
    if healed:
        lmap[low] = healed
        if norm:
            lmap[norm] = healed
        return healed
    return None


def _make_monogram_crest(label, size=180, bg=(16, 132, 92)):
    im = Image.new("RGBA", (size, size), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    d.ellipse((4, 4, size - 4, size - 4), fill=bg, outline=(255, 255, 255, 240), width=6)
    d.ellipse((14, 14, size - 14, size - 14), outline=(255, 255, 255, 110), width=2)
    short = _clean_ui_text(label)[:2] or "AJ"
    f = fnt(int(size * 0.36), True)
    bb = d.textbbox((0, 0), short, font=f)
    tx = size / 2.0 - (bb[0] + bb[2]) / 2.0
    ty = size / 2.0 - (bb[1] + bb[3]) / 2.0
    d.text((tx, ty), short, font=f, fill=(255, 255, 255))
    return im


def _download_logo_to_path(url, p):
    for attempt in range(2):
        try:
            req = urllib.request.Request(
                url,
                headers={
                    "User-Agent": CHROME_UA,
                    "Accept": "image/avif,image/webp,image/apng,image/*,*/*;q=0.8",
                    "Referer": "https://www.espn.com/",
                }
            )
            with urllib.request.urlopen(req, timeout=10) as r:
                raw_bytes = r.read()
            img = Image.open(BytesIO(raw_bytes)).convert("RGBA")
            img.save(p)
            return True
        except Exception:
            if attempt == 0:
                time.sleep(0.35)
    return False


def get_logo(url, cache_dir, key, fallback_bg=(16, 132, 92), en_name=""):
    import hashlib
    urls_to_try = []
    if url:
        urls_to_try.append(url)
    for try_idx in range(2):
        if try_idx == 1:
            # 1차 URL이 없거나 404 실패 시 실시간 검색 API로 자가 치유
            q = en_name or key
            healed = _search_live_soccer_logo(q)
            if healed and healed not in urls_to_try:
                urls_to_try.append(healed)
            else:
                break
        if try_idx >= len(urls_to_try):
            continue
        cur_u = urls_to_try[try_idx]
        h = hashlib.md5(f"{key}|{cur_u}".encode("utf-8")).hexdigest()[:12]
        p = os.path.join(cache_dir, f"{re.sub(r'[^a-zA-Z0-9_-]', '_', str(key))}_{h}.png")
        if not os.path.exists(p):
            ok = _download_logo_to_path(cur_u, p)
            if not ok:
                print(f"[LOGO] download failed ({key} | {cur_u}) -> trying self-heal")
                continue
        try:
            _LOGO_STATS["real"] += 1
            return Image.open(p).convert("RGBA")
        except Exception:
            continue

    _LOGO_STATS["fallback"] += 1
    if key not in _LOGO_STATS["failed_keys"]:
        _LOGO_STATS["failed_keys"].append(key)
    return _make_monogram_crest(key, size=180, bg=fallback_bg)


def paste_logo(canvas, logo, cx, cy, size):
    if logo is None:
        return
    im = logo.copy()
    im.thumbnail((size, size), Image.LANCZOS)
    canvas.paste(im, (int(cx - im.width / 2), int(cy - im.height / 2)), im)


def make_gradient_bg(w, h, c1=BG_TOP, c2=BG_BOT):
    img = Image.new("RGB", (w, h), c1)
    draw = ImageDraw.Draw(img)
    for y in range(h):
        t = y / max(1, h - 1)
        col = tuple(int(c1[i] + (c2[i] - c1[i]) * t) for i in range(3))
        draw.line([(0, y), (w, y)], fill=col)
    return img


def draw_rounded(draw, box, r, fill, outline=None, width=1):
    draw.rounded_rectangle(box, radius=r, fill=fill, outline=outline, width=width)


def draw_text_center(draw, cx, y, text, font, fill):
    bb = draw.textbbox((0, 0), text, font=font)
    draw.text((cx - (bb[2] - bb[0]) / 2, y), text, font=font, fill=fill)


def draw_text_right(draw, rx, y, text, font, fill):
    bb = draw.textbbox((0, 0), text, font=font)
    draw.text((rx - (bb[2] - bb[0]), y), text, font=font, fill=fill)


def draw_text_center_v(draw, cx, cy, text, font, fill):
    """글자 실제 잉크 바운딩박스(bb[0..3]) 기준 가로·세로 완벽 정중앙 배치"""
    bb = draw.textbbox((0, 0), text, font=font)
    tx = cx - (bb[0] + bb[2]) / 2.0
    ty = cy - (bb[1] + bb[3]) / 2.0
    draw.text((tx, ty), text, font=font, fill=fill)


def draw_text_left_v(draw, x, cy, text, font, fill):
    """왼쪽 x 정렬 + 세로 정중앙 cy 배치"""
    bb = draw.textbbox((0, 0), text, font=font)
    ty = cy - (bb[1] + bb[3]) / 2.0
    draw.text((x - bb[0], ty), text, font=font, fill=fill)


def draw_text_right_v(draw, rx, cy, text, font, fill):
    """오른쪽 rx 정렬 + 세로 정중앙 cy 배치"""
    bb = draw.textbbox((0, 0), text, font=font)
    tx = rx - bb[2]
    ty = cy - (bb[1] + bb[3]) / 2.0
    draw.text((tx, ty), text, font=font, fill=fill)


def format_date_range_ko(games, fallback_date_str="", spoken=False):
    """선택된 경기들의 실제 KST 시작~종료 날짜 범위 반환 (예: '1월 2일~3일', 단일일은 '1월 2일')"""
    dates = sorted({str(g.get("date_full") or "").strip()[:10] for g in (games or []) if len(str(g.get("date_full") or "").strip()) >= 10})
    if not dates and fallback_date_str:
        dates = [fallback_date_str[:10]]
    if not dates:
        return ""
    try:
        m1, d1 = int(dates[0][5:7]), int(dates[0][8:10])
        if len(dates) == 1 or dates[0] == dates[-1]:
            return f"{m1}월 {d1}일"
        m2, d2 = int(dates[-1][5:7]), int(dates[-1][8:10])
        sep = "에서 " if spoken else "~"
        if m1 == m2:
            return f"{m1}월 {d1}일{sep}{d2}일"
        return f"{m1}월 {d1}일{sep}{m2}월 {d2}일"
    except Exception:
        return dates[0][5:]


def format_date_range_short(games, fallback_date_str=""):
    """제목 태그용 짧은 날짜 범위 (예: '1/2~3', '1/31~2/2', 단일일 '1/2')"""
    dates = sorted({str(g.get("date_full") or "").strip()[:10] for g in (games or []) if len(str(g.get("date_full") or "").strip()) >= 10})
    if not dates and fallback_date_str:
        dates = [fallback_date_str[:10]]
    if not dates:
        return ""
    try:
        m1, d1 = int(dates[0][5:7]), int(dates[0][8:10])
        if len(dates) == 1 or dates[0] == dates[-1]:
            return f"{m1}/{d1}"
        m2, d2 = int(dates[-1][5:7]), int(dates[-1][8:10])
        if m1 == m2:
            return f"{m1}/{d1}~{d2}"
        return f"{m1}/{d1}~{m2}/{d2}"
    except Exception:
        return dates[0][5:].replace("-", "/")


def format_window_label_ko(window_mode):
    if window_mode == "sat_sun":
        return "토 밤~일 아침"
    if window_mode == "sun_tue":
        return "일 밤~월화 아침"
    return ""


def format_window_spoken_ko(window_mode):
    if window_mode == "sat_sun":
        return "토요일 밤부터 일요일 아침 일정"
    if window_mode == "sun_tue":
        return "일요일 밤부터 화요일 아침 일정"
    return ""


def fit_font(draw, text, max_w, start_sz, min_sz=18, bold=True):
    """텍스트가 max_w를 절대 넘지 않도록 폰트 크기 자동 축소 (글자 겹침 원천 차단)"""
    sz = start_sz
    while sz >= min_sz:
        fn = fnt(sz, bold)
        bb = draw.textbbox((0, 0), text, font=fn)
        if (bb[2] - bb[0]) <= max_w:
            return fn, (bb[2] - bb[0])
        sz -= 2
    fn = fnt(min_sz, bold)
    bb = draw.textbbox((0, 0), text, font=fn)
    return fn, (bb[2] - bb[0])


def draw_pill(draw, x, y, text, font, bg, fg, pad_x=16, pad_y=7, outline=None):
    bb = draw.textbbox((0, 0), text, font=font)
    tw, th = bb[2] - bb[0], bb[3] - bb[1]
    w, h = tw + pad_x * 2, th + pad_y * 2
    draw_rounded(draw, (x, y, x + w, y + h), int(h / 2), bg, outline=outline, width=2 if outline else 0)
    draw.text((x + pad_x, y + pad_y - bb[1] // 2), text, font=font, fill=fg)
    return w, h


def _parse_soccer_utc_ms(m):
    if m.get("utcMs"):
        return int(m["utcMs"])
    ko_str = str(m.get("kickoff_kst") or m.get("time") or "").strip()
    if not ko_str:
        return 0
    try:
        date_p, time_p = ko_str.split(" ", 1)
        y, mo, d = map(int, date_p.split("-"))
        hh, mm = map(int, time_p.split(":")[:2])
        dt = datetime(y, mo, d, hh, mm, tzinfo=KST)
        return int(dt.timestamp() * 1000)
    except Exception:
        return 0


def _resolve_soccer_window_bounds(window_mode, now_kst=None):
    """주말 축구 2분할 KST 시간대 계산:
    - sat_sun: 토요일 15:00 KST ~ 일요일 13:00 KST (토 밤~일 아침)
    - sun_tue: 일요일 15:00 KST ~ 화요일 13:00 KST (일 밤~월화 아침)
    """
    now = now_kst or datetime.now(KST)
    wd = now.weekday()  # Mon=0 .. Sat=5, Sun=6
    eff_mode = window_mode
    if eff_mode == "auto":
        if wd == 5:
            eff_mode = "sat_sun"
        elif wd == 6:
            eff_mode = "sun_tue"
        else:
            return "all", None, None

    if eff_mode == "sat_sun":
        # 현재가 일요일 13시 전이면 어제(토) 기준, 아니면 다가올 토요일(또는 오늘 토요일) 기준
        if wd == 6 and now.hour < 13:
            sat_date = (now - timedelta(days=1)).date()
        else:
            days_to_sat = (5 - wd) % 7
            sat_date = (now + timedelta(days=days_to_sat)).date()
        start_dt = datetime(sat_date.year, sat_date.month, sat_date.day, 15, 0, tzinfo=KST)
        end_dt = start_dt + timedelta(hours=22)  # Sun 13:00 KST
        return "sat_sun", int(start_dt.timestamp() * 1000), int(end_dt.timestamp() * 1000)

    if eff_mode == "sun_tue":
        # 현재가 월/화 13시 전이면 직전 일요일 기준, 아니면 다가올 일요일(또는 오늘 일요일) 기준
        if wd == 0 or (wd == 1 and now.hour < 13):
            days_back = (wd - 6) % 7
            sun_date = (now - timedelta(days=days_back)).date()
        else:
            days_to_sun = (6 - wd) % 7
            sun_date = (now + timedelta(days=days_to_sun)).date()
        start_dt = datetime(sun_date.year, sun_date.month, sun_date.day, 15, 0, tzinfo=KST)
        end_dt = start_dt + timedelta(hours=46)  # Tue 13:00 KST
        return "sun_tue", int(start_dt.timestamp() * 1000), int(end_dt.timestamp() * 1000)

    return "all", None, None


def select_upcoming_games(raw, sport, max_games=5, window_mode="auto", now_kst=None):
    matches = raw if isinstance(raw, list) else raw.get("matches", [])
    now_dt = now_kst or datetime.now(KST)
    now_ms = int(now_dt.astimezone(timezone.utc).timestamp() * 1000)
    if sport == "nba":
        upcoming = [m for m in matches if (m.get("utcMs") or 0) > now_ms and not m.get("score_raw")]
        upcoming.sort(key=lambda x: x.get("utcMs", 0))
        if not upcoming:
            return [], "all"
        def _nba_kst_date(m):
            t_str = str(m.get("time_kst") or m.get("date_kst") or "").strip()
            if len(t_str) >= 10 and t_str[4] == "-" and t_str[7] == "-":
                return t_str[:10]
            return datetime.fromtimestamp((m.get("utcMs") or 0) / 1000.0, tz=KST).strftime("%Y-%m-%d")

        first_date = _nba_kst_date(upcoming[0])
        pool = [m for m in upcoming if _nba_kst_date(m) == first_date]
        def interest_score(m):
            shin = float(m.get("shin_h") or 50)
            mod = float(m.get("model_win_h") or shin)
            inj = len(m.get("injuries_h") or []) + len(m.get("injuries_a") or [])
            ou_bonus = 4.0 if m.get("ou_pattern") in ("high", "low") else 0.0
            return abs(shin - mod) * 2.0 + min(inj, 8) + ou_bonus
        if max_games and max_games > 0:
            selected = sorted(pool, key=interest_score, reverse=True)[:max_games]
        else:
            selected = list(pool)
        selected.sort(key=lambda x: x.get("utcMs", 0))
        return selected, "all"
    else:
        upcoming = []
        for m in matches:
            ms = _parse_soccer_utc_ms(m)
            st = str(m.get("status") or "").upper()
            score_obj = m.get("score") or {}
            final_sc = score_obj.get("final") if isinstance(score_obj, dict) else m.get("score_raw")
            if ms > now_ms and st in ("PRE", "", "SCHEDULED") and not final_sc:
                m["_utcMs"] = ms
                upcoming.append(m)
        upcoming.sort(key=lambda x: x["_utcMs"])
        if not upcoming:
            return [], window_mode

        eff_window, win_start_ms, win_end_ms = _resolve_soccer_window_bounds(window_mode, now_kst=now_dt)
        if win_start_ms is not None and win_end_ms is not None:
            pool = [m for m in upcoming if win_start_ms <= m["_utcMs"] <= win_end_ms]
            print(f"[WINDOW] soccer mode={eff_window} ({format_window_label_ko(eff_window)}): {len(pool)}/{len(upcoming)} matches matched")
        else:
            first_ms = upcoming[0]["_utcMs"]
            pool = [m for m in upcoming if m["_utcMs"] - first_ms <= 24 * 3600 * 1000]
            print(f"[WINDOW] soccer mode=all (24h): {len(pool)}/{len(upcoming)} matches matched")

        if not pool:
            return [], eff_window

        big5 = ("Premier League", "La Liga", "Bundesliga", "Serie A", "Ligue 1", "UCL", "Champions")
        def score_match(m):
            lg = str(m.get("league", ""))
            is_big = 2 if any(k.lower() in lg.lower() for k in big5) else 0
            r5 = (m.get("metrics") or {}).get("recent_5g") or m.get("recent_5g") or {}
            has_r5 = 1 if (isinstance(r5, dict) and r5.get("home") and r5.get("away")) else 0
            vol = m.get("volatility_alert") or {}
            has_vol = 1 if (isinstance(vol, dict) and vol.get("badge_label_ko")) else 0
            dc = (m.get("metrics") or {}).get("dixon_coles") or {}
            has_ou = 1 if dc.get("ou_pattern") in ("high", "low") else 0
            return (-is_big, -has_r5, -has_ou, -has_vol, m.get("_utcMs", 0))
        pool.sort(key=score_match)
        selected = pool[:max_games] if (max_games and max_games > 0) else list(pool)
        selected.sort(key=lambda x: x["_utcMs"])
        return selected, eff_window


def _judge_r5_luck(pts, xpts):
    if pts is None or xpts is None:
        return "실력대로", CARD_SUB, MUTED
    diff = float(pts) - float(xpts)
    if diff <= -2.0:
        return "불운·반등", EMERALD_BG, EMERALD
    if diff <= -1.0:
        return "약간 불운", BLUE_BG, BLUE
    if diff >= 2.0:
        return "거품 주의", RED_BG, ROSE
    if diff >= 1.2:
        return "약간 과열", AMBER_BG, YELLOW
    return "실력대로", CARD_SUB, SUB_TXT


def _safe_float(v, default=None):
    try:
        if v is None or v == "":
            return default
        return float(v)
    except Exception:
        return default


def _extract_r5_side(r5, side):
    """/api/soccer/matches의 recent_5g.home/away(sot_for, sot_against, xg, xga, pts, xpts) 및 raw 문자열 모두 안전 파싱"""
    d = r5.get(side) if isinstance(r5, dict) else None
    if isinstance(d, dict):
        sot = _safe_float(d.get("sot_for") if d.get("sot_for") is not None else d.get("sot"))
        sota = _safe_float(d.get("sot_against") if d.get("sot_against") is not None else d.get("sota"))
        xg = _safe_float(d.get("xg"))
        xga = _safe_float(d.get("xga"))
        pts = _safe_float(d.get("pts"))
        xpts = _safe_float(d.get("xpts"))
        if any(v is not None for v in (sot, xg, pts)):
            return {
                "sot": sot, "sota": sota,
                "xg": xg, "xga": xga,
                "pts": pts, "xpts": xpts,
                "status": d.get("status"),
            }
    raw = r5.get("raw") if isinstance(r5, dict) else None
    if isinstance(raw, str) and "|" in raw:
        try:
            part = raw.split("|")[0 if side == "home" else 1].strip()
            vals = [_safe_float(x) for x in part.split("/")]
            if len(vals) >= 6 and any(v is not None for v in vals[:3]):
                return {
                    "sot": vals[0], "sota": vals[1],
                    "xg": vals[2], "xga": vals[3],
                    "pts": vals[4], "xpts": vals[5],
                    "status": None,
                }
        except Exception:
            pass
    return None


def _pick_unique_closer(candidates, used_closers):
    """같은 영상 내 경기별 마무리 멘트 중복 0% 보장"""
    if used_closers is None:
        return candidates[0][1]
    for key, text in candidates:
        if key not in used_closers:
            used_closers.add(key)
            return text
    return candidates[0][1]


def normalize_game(m, sport, idx=0, used_closers=None):
    t_str = str(m.get("time", ""))
    hhmm = t_str.split(" ")[-1] if " " in t_str else t_str[:5]

    if sport == "nba":
        ko_h = NBA_KO.get(m.get("home", ""), m.get("home", ""))
        ko_a = NBA_KO.get(m.get("away", ""), m.get("away", ""))
        shin_h = float(m.get("shin_h") or 50.0)
        shin_a = float(m.get("shin_a") or 50.0)
        mod_h = float(m.get("model_win_h") or shin_h)
        mod_a = round(100.0 - mod_h, 1)
        inj_h = [x for x in (m.get("injuries_h") or []) if x.get("code") == "OUT"]
        inj_a = [x for x in (m.get("injuries_a") or []) if x.get("code") == "OUT"]
        rk_h = m.get("ranks_h") or {}
        rk_a = m.get("ranks_a") or {}

        efg_h, efg_a = _safe_float(m.get("efg_h")), _safe_float(m.get("efg_a"))
        opp_efg_h, opp_efg_a = _safe_float(m.get("opp_efg_h")), _safe_float(m.get("opp_efg_a"))
        tp_h, tp_a = _safe_float(m.get("tp_pct_h")), _safe_float(m.get("tp_pct_a"))
        opp_tp_h, opp_tp_a = _safe_float(m.get("opp_tp_pct_h")), _safe_float(m.get("opp_tp_pct_a"))
        net_h, net_a = _safe_float(m.get("netrtg_h"), 0.0), _safe_float(m.get("netrtg_a"), 0.0)
        pace_h, pace_a = _safe_float(m.get("pace_h"), 99.5), _safe_float(m.get("pace_a"), 99.5)

        # v4.5 신규 반영: AI 다득점/저득점 패턴 & AI 예상 총점 & L10 최근 10경기 흐름
        ou_pattern = str(m.get("ou_pattern") or "").strip().lower()
        ou_label = "다득점 패턴" if ou_pattern == "high" else ("저득점 패턴" if ou_pattern == "low" else "")
        proj_h_f = _safe_float(m.get("proj_h"))
        proj_a_f = _safe_float(m.get("proj_a"))
        model_total = _safe_float(m.get("model_total"))
        if model_total is None and proj_h_f is not None and proj_a_f is not None:
            model_total = round(proj_h_f + proj_a_f, 1)
        total_line_f = _safe_float(m.get("total_line"))

        l10_h_str = str(m.get("l10_h") or "").strip()
        l10_a_str = str(m.get("l10_a") or "").strip()
        l10_w_h = _parse_l10_wins(l10_h_str)
        l10_w_a = _parse_l10_wins(l10_a_str)
        is_close_boundary = (45.0 <= shin_h <= 55.0) or (45.0 <= mod_h <= 55.0)
        l10_edge_team = None
        if is_close_boundary and l10_w_h is not None and l10_w_a is not None and abs(l10_w_h - l10_w_a) >= 2:
            l10_edge_team = ko_h if l10_w_h > l10_w_a else ko_a

        fat = []
        if m.get("b2b_h"):
            fat.append(f"{ko_h} 백투백")
        if m.get("b2b_a"):
            fat.append(f"{ko_a} 백투백")
        if m.get("is_3in4_h"):
            fat.append(f"{ko_h} 4일3경기")
        if m.get("is_3in4_a"):
            fat.append(f"{ko_a} 4일3경기")
        fat_str = " · ".join(fat[:2]) if fat else "양 팀 정상 휴식"
        gap = round(abs(shin_h - mod_h), 1)

        fav_name = ko_h if shin_h >= shin_a else ko_a
        fav_shin = max(shin_h, shin_a)
        fav_mod = mod_h if shin_h >= shin_a else mod_a

        # 핵심 훅 배지 & 썸네일 태그
        if gap >= 6.0:
            hook_badge = f"▲ 시장-AI {gap:.1f}%p 시각 차"
            thumb_tag = f"AI {gap:.0f}%p 괴리"
            tag_bg, tag_fg = RED_BG, ROSE
            priority = 90 + gap
        elif ou_label:
            hook_badge = f"★ AI {ou_label} 포착 · 총점 {m.get('total_line', '-')}"
            thumb_tag = f"AI {ou_label}"
            tag_bg, tag_fg = (AMBER_BG, YELLOW) if ou_pattern == "high" else (BLUE_BG, BLUE)
            priority = 86
        elif l10_edge_team:
            hook_badge = f"★ 박빙 구도 · 최근 10G {l10_edge_team} 우세 ({l10_h_str} vs {l10_a_str})"
            thumb_tag = f"10G {l10_edge_team} 기세"
            tag_bg, tag_fg = EMERALD_BG, EMERALD
            priority = 84
        elif fat:
            hook_badge = f"▲ 체력 변수 · {fat[0]}"
            thumb_tag = fat[0]
            tag_bg, tag_fg = AMBER_BG, YELLOW
            priority = 80
        elif (rk_h.get("tp_pct") and rk_h["tp_pct"] <= 8 and rk_a.get("opp_tp_pct") and rk_a["opp_tp_pct"] >= 22):
            hook_badge = f"★ {ko_h} 3점 {rk_h['tp_pct']}위 vs 외곽수비 {rk_a['opp_tp_pct']}위"
            thumb_tag = f"3점 {rk_h['tp_pct']}위 vs {rk_a['opp_tp_pct']}위"
            tag_bg, tag_fg = EMERALD_BG, EMERALD
            priority = 85
        elif len(inj_h) + len(inj_a) >= 4:
            hook_badge = f"● 다수 결장 · 홈 {len(inj_h)}명 / 원정 {len(inj_a)}명"
            thumb_tag = f"결장 {len(inj_h)+len(inj_a)}명 변수"
            tag_bg, tag_fg = AMBER_BG, YELLOW
            priority = 75
        else:
            hook_badge = f"● 순효율 격차 {abs(net_h - net_a):.1f}점 · 총점 {m.get('total_line', '-')}"
            thumb_tag = f"NetRtg {abs(net_h - net_a):.1f}차"
            tag_bg, tag_fg = BLUE_BG, BLUE
            priority = 50 + abs(net_h - net_a)

        # 5문장 심층 스토리 나레이션
        if gap >= 12.0:
            if fav_mod < fav_shin:
                s1 = (
                    f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 오늘 경기 중 시장과 AI의 시각 차가 무려 {gap:.1f}퍼센트포인트로 크게 벌어진 주목 매치업입니다. "
                    f"시장은 {tts_clean(fav_name)} 쪽을 {fav_shin:.0f}퍼센트로 보지만, AI 모델은 {fav_mod:.0f}퍼센트까지 낮춰 잡으며 이변 가능성을 경고했습니다."
                )
            else:
                s1 = (
                    f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, AI 모델이 시장보다 {gap:.1f}퍼센트포인트나 더 확실한 우세를 점친 경기입니다. "
                    f"시장 승률은 {tts_clean(fav_name)} {fav_shin:.0f}퍼센트 수준이지만, AI는 {fav_mod:.0f}퍼센트로 격차를 크게 벌렸습니다."
                )
        elif gap >= 5.0:
            if fav_mod > fav_shin:
                s1_pool = [
                    f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)} 경기는 AI가 시장 우세팀 쪽 손을 더 강하게 들어줬습니다. 시장 기대 승률 {fav_shin:.0f}퍼센트 대비 AI는 {tts_clean(fav_name)} 승률을 {fav_mod:.0f}퍼센트까지 올려 잡았습니다.",
                    f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)} 대결에서는 시장이 {tts_clean(fav_name)} 우세를 {fav_shin:.0f}퍼센트로 평가한 가운데, AI 모델은 {gap:.1f}퍼센트포인트 더 높은 {fav_mod:.0f}퍼센트를 매겼습니다.",
                ]
                s1 = s1_pool[idx % len(s1_pool)]
            else:
                s1_pool = [
                    f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)} 매치업은 시장의 쏠림에 AI가 제동을 걸었습니다. 시장은 {tts_clean(fav_name)} 승률을 {fav_shin:.0f}퍼센트로 보지만 AI는 {fav_mod:.0f}퍼센트로 {gap:.1f}퍼센트포인트 낮춰 잡았습니다.",
                    f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)} 대결은 숫자 이면을 꼭 짚어봐야 합니다. {tts_clean(fav_name)} 시장 승률 {fav_shin:.0f}퍼센트보다 AI 판단은 {fav_mod:.0f}퍼센트로 한결 신중합니다.",
                ]
                s1 = s1_pool[idx % len(s1_pool)]
        elif abs(shin_h - shin_a) <= 10.0:
            s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시장과 AI 모두 어느 한쪽 손을 쉽게 들지 못하는 팽팽한 접전 매치업입니다."
        else:
            strong = ko_h if net_h >= net_a else ko_a
            s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시즌 순효율 마진에서 {tts_clean(strong)} 쪽 체급 우위가 분명하지만 세부 슈팅 상성을 꼭 뜯어봐야 하는 경기입니다."

        # 문장 2: 유효 야투율(eFG%) 공수 밸런스 비교
        if efg_h and efg_a and opp_efg_h and opp_efg_a:
            efg_diff = efg_h - efg_a
            def_diff = opp_efg_a - opp_efg_h
            net_diff = (efg_h - opp_efg_h) - (efg_a - opp_efg_a)
            rk_efg_h, rk_efg_a = rk_h.get("efg"), rk_a.get("efg")
            rk_opp_h, rk_opp_a = rk_h.get("opp_efg"), rk_a.get("opp_efg")

            if abs(net_diff) < 1.8 and abs(efg_diff) < 2.0 and abs(def_diff) < 2.0:
                if (rk_efg_h or 15) >= 20 and (rk_efg_a or 15) >= 20:
                    s2_tail = "양 팀 모두 슈팅 지표가 하위권에서 큰 차이가 나지 않아, 당일 야투 컨디션이 승부를 가를 전망입니다."
                else:
                    s2_tail = "양 팀의 공수 슈팅 지표가 팽팽하게 맞물려 있어 당일 슛 감각과 수비 집중력 싸움이 될 전망입니다."
            elif abs(def_diff) >= 2.0 and (efg_diff * def_diff <= 0 or abs(def_diff) >= abs(efg_diff) * 1.5):
                def_dom = ko_h if def_diff > 0 else ko_a
                def_rk = rk_opp_h if def_diff > 0 else rk_opp_a
                off_dom = ko_h if efg_diff > 0 else ko_a
                rk_txt = f"리그 {def_rk}위로 " if def_rk and def_rk <= 5 else ""
                if def_dom != off_dom and abs(efg_diff) >= 0.2:
                    s2_tail = f"공격 효율은 {i_ga(tts_clean(off_dom))} 근소하게 앞서지만, 상대 슈팅 허용에서 {i_ga(tts_clean(def_dom))} {rk_txt}수비 억지력이 뚜렷해 전체 공수 슈팅 밸런스는 {i_ga(tts_clean(def_dom))} 한 수 위입니다."
                else:
                    s2_tail = f"특히 상대 슈팅 허용에서 {i_ga(tts_clean(def_dom))} {rk_txt}수비 억지력이 크게 앞서 전체 공수 슈팅 밸런스에서 우위를 점합니다."
            elif efg_diff * def_diff > 0 and abs(net_diff) >= 1.8:
                dom = ko_h if net_diff > 0 else ko_a
                s2_tail = f"공격 효율과 슈팅 허용 수비 모두에서 {i_ga(tts_clean(dom))} 앞서며 전체 슈팅 밸런스가 뚜렷하게 우세합니다."
            elif abs(efg_diff) >= 2.0:
                off_dom = ko_h if efg_diff > 0 else ko_a
                s2_tail = f"슈팅 공격 효율에서 {i_ga(tts_clean(off_dom))} 뚜렷한 우위를 보이며 야투 완성도에서 앞서고 있습니다."
            else:
                dom = ko_h if net_diff >= 0 else ko_a
                s2_tail = f"공수 슈팅 밸런스를 종합하면 {i_ga(tts_clean(dom))} 근소하게 앞서는 흐름입니다."

            s2 = (
                f"먼저 슈팅 공격 효율을 보면 {i_ga(tts_clean(ko_h))} {efg_h:.1f}퍼센트, {i_ga(tts_clean(ko_a))} {efg_a:.1f}퍼센트이고, "
                f"상대 슈팅 허용은 각각 {opp_efg_h:.1f}퍼센트와 {opp_efg_a:.1f}퍼센트입니다. {s2_tail}"
            )
        else:
            s2 = "두 팀의 시즌 공격 효율과 수비 억지력을 비교하면 페인트존 마무리와 야투 성공률에서 승부처가 갈립니다."

        # 문장 3: 3점 화력 vs 외곽 수비 30팀 순위 충돌
        rk_tp_h, rk_tp_a = rk_h.get("tp_pct"), rk_a.get("tp_pct")
        rk_otp_h, rk_otp_a = rk_h.get("opp_tp_pct"), rk_a.get("opp_tp_pct")
        if tp_h and tp_a and rk_tp_h and rk_otp_a:
            if rk_tp_h <= 10 and rk_otp_a >= 18:
                s3 = (
                    f"외곽에서는 {tts_clean(ko_h)}의 3점 화력이 리그 {rk_tp_h}위로 매서운 반면, "
                    f"{tts_clean(ko_a)}의 3점 수비가 {rk_otp_a}위로 흔들려 외곽포에서 격차가 벌어질 수 있습니다."
                )
            elif rk_tp_a and rk_otp_h and rk_tp_a <= 10 and rk_otp_h >= 18:
                s3 = (
                    f"3점 매치업은 원정 {tts_clean(ko_a)} 쪽이 유리합니다. "
                    f"{tts_clean(ko_a)}의 3점 성공률이 리그 {rk_tp_a}위인데 {tts_clean(ko_h)}의 외곽 허용이 {rk_otp_h}위로 헐거운 편입니다."
                )
            elif rk_tp_h >= 21 and rk_otp_a <= 12:
                s3 = (
                    f"외곽 공격은 {tts_clean(ko_h)}에게 부담이 큽니다. "
                    f"{tts_clean(ko_h)}의 3점 성공률이 {rk_tp_h}위로 하위권인데, {tts_clean(ko_a)}의 3점 수비가 리그 {rk_otp_a}위로 단단해 페인트존 돌파 비중이 중요해졌습니다."
                )
            elif rk_tp_h >= 21 and rk_otp_a >= 21:
                s3 = (
                    f"3점 대결은 변수가 큽니다. {tts_clean(ko_h)}의 3점 성공률이 {rk_tp_h}위로 낮지만, "
                    f"{tts_clean(ko_a)} 역시 3점 허용 {rk_otp_a}위로 외곽이 열려 있어 평소보다 외곽 슛이 터지느냐가 관건입니다."
                )
            elif rk_tp_a and abs(rk_tp_h - rk_tp_a) >= 10:
                better_3p = ko_h if rk_tp_h < rk_tp_a else ko_a
                b_rk = min(rk_tp_h, rk_tp_a)
                w_rk = max(rk_tp_h, rk_tp_a)
                s3 = (
                    f"외곽 슈팅 완성도는 리그 30팀 순위 기준 {tts_clean(better_3p)} 쪽이 {b_rk}위 대 {w_rk}위로 앞서며, "
                    f"상대 외곽 로테이션을 얼마나 흔드느냐가 승부처입니다."
                )
            else:
                s3_pool = [
                    f"3점 라인 밖에서는 {tts_clean(ko_h)} 3점 성공률 {rk_tp_h}위와 {tts_clean(ko_a)} 외곽 허용 {rk_otp_a}위가 맞물려, 코너 3점 효율이 경기 흐름을 가를 구도입니다.",
                    f"외곽 수치만 보면 {tts_clean(ko_h)} 3점 성공률 {rk_tp_h}위 대 {tts_clean(ko_a)} 3점 수비 {rk_otp_a}위로, 오픈 찬스를 먼저 살리는 팀이 주도권을 쥡니다.",
                ]
                s3 = s3_pool[idx % len(s3_pool)]
        elif tp_h and tp_a:
            s3 = f"3점 성공률은 {tts_clean(ko_h)} {tp_h:.1f}퍼센트 대 {tts_clean(ko_a)} {tp_a:.1f}퍼센트로, 외곽 수비 로테이션 집중력이 핵심입니다."
        else:
            s3 = "외곽 슈팅과 리바운드 단속에서 먼저 리듬을 잡는 팀이 3쿼터 이후 주도권을 쥘 가능성이 높습니다."

        # 문장 4: 순효율 마진 & 경기 속도·총점 + v4.5 AI 다득점/저득점 패턴 연계
        rk_net_h, rk_net_a = rk_h.get("netrtg"), rk_a.get("netrtg")
        rk_pace_h, rk_pace_a = rk_h.get("pace"), rk_a.get("pace")
        tot_line = m.get("total_line", "-")
        if rk_net_h and rk_net_a:
            net_gap_rk = abs(rk_net_h - rk_net_a)
            pace_diff = abs(pace_h - pace_a)
            if net_gap_rk >= 10:
                net_lead = f"체급 지표인 30팀 순효율 순위에서는 {tts_clean(ko_h)} {rk_net_h}위, {tts_clean(ko_a)} {rk_net_a}위로 격차가 뚜렷합니다."
            else:
                net_lead = f"30팀 순효율 순위는 {tts_clean(ko_h)} {rk_net_h}위 대 {tts_clean(ko_a)} {rk_net_a}위입니다."

            if ou_pattern == "high" and model_total is not None and total_line_f is not None:
                pace_tail = f" 특히 AI 예상 총점이 {model_total:.1f}점으로 시장 기준점 {total_line_f:.1f}점을 웃돌며 다득점 패턴 신호가 켜져 있어, 시원한 공격전 흐름을 주목할 만합니다."
            elif ou_pattern == "low" and model_total is not None and total_line_f is not None:
                pace_tail = f" 특히 AI 예상 총점이 {model_total:.1f}점으로 시장 기준점 {total_line_f:.1f}점을 밑돌며 저득점 패턴 신호가 포착돼, 수비 중심의 빡빡한 득점 흐름이 예상됩니다."
            elif pace_diff >= 2.5 and ((rk_pace_h and rk_pace_h <= 5) or (rk_pace_a and rk_pace_a <= 5)):
                fast_tm = ko_h if pace_h > pace_a else ko_a
                fast_rk = rk_pace_h if pace_h > pace_a else rk_pace_a
                slow_tm = ko_a if pace_h > pace_a else ko_h
                slow_rk = rk_pace_a if pace_h > pace_a else rk_pace_h
                pace_tail = f" 특히 {i_ga(tts_clean(fast_tm))} 경기 속도 리그 {fast_rk}위로 템포를 끌어올리는 반면 {eun_neun(tts_clean(slow_tm))} {slow_rk}위로 속도를 조절해, 어느 쪽 템포에 말리느냐가 예상 총점 {tot_line}점의 핵심입니다."
            elif rk_pace_h and rk_pace_a and rk_pace_h <= 8 and rk_pace_a <= 8:
                pace_tail = f" 두 팀 모두 경기 속도 {pace_h:.1f} 대 {pace_a:.1f}로 리그 최상위권의 빠른 농구를 구사해, 예상 총점 {tot_line}점의 화력전 양상이 유력합니다."
            elif rk_pace_h and rk_pace_a and rk_pace_h >= 20 and rk_pace_a >= 20:
                pace_tail = f" 양 팀 모두 경기 속도 {pace_h:.1f} 대 {pace_a:.1f}로 템포가 느린 편이라, 예상 총점 {tot_line}점 선에서 하프코트 공방이 예상됩니다."
            else:
                pace_tail = f" 경기당 속도는 {pace_h:.1f} 대 {pace_a:.1f}, 예상 총점 라인은 {tot_line}점으로 잡혀 있습니다."
            s4 = net_lead + pace_tail
        else:
            s4 = f"양 팀 순효율 마진은 {net_h:+.1f} 대 {net_a:+.1f}이며, 예상 총점 라인은 {tot_line}점 수준입니다."

        # 문장 5: 경기 고유 변수 마무리 (v4.5 박빙 구간 L10 흐름 우선 포함, 중복 0% 보장)
        nba_closers = []
        if l10_edge_team:
            nba_closers.append((
                f"nba_l10_{idx}",
                f"특히 45에서 55퍼센트 박빙 경계 구도인 만큼, 최근 10경기 전적에서 {l10_h_str} 대 {l10_a_str}로 기세가 앞서는 {tts_clean(l10_edge_team)} 쪽 흐름이 승부처에 이어질지 주목해 보세요."
            ))
        if fat:
            nba_closers.append((f"nba_fat_{idx}", f"무엇보다 {tts_clean(fat_str)} 강행군이 걸려 있어 4쿼터 후반 체력 저하와 수비 집중력 흔들림을 반드시 체크해야 합니다."))
        if len(inj_h) + len(inj_a) >= 3:
            nba_closers.append((f"nba_inj_{idx}", f"홈 {len(inj_h)}명, 원정 {len(inj_a)}명의 결장 변수가 적지 않은 만큼 경기 직전 최종 선발 라인업과 로테이션 확인이 필수입니다."))
        if gap >= 5.0:
            nba_closers.append(("nba_gap", f"시장과 AI의 시각 차가 {gap:.1f}퍼센트포인트나 벌어져 있는 만큼, 초반 1쿼터 야투 감각이 어느 쪽으로 기우는지 주목해 보세요."))
        nba_fb = [
            ("nba_fb0", "양 팀 일정 부담이 크지 않아 시즌 슈팅 효율과 외곽 수비 지표가 정직하게 반영될 가능성이 높은 경기입니다."),
            ("nba_fb1", f"벤치 구간 득점력과 후반 클러치 타임 턴오버 관리가 {wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}의 희비를 가를 핵심 변수입니다."),
            ("nba_fb2", "전반전 페이스 싸움에서 원하는 템포를 먼저 끌어내는 팀이 후반 승부처에서도 유리한 고지를 점할 전망입니다."),
            ("nba_fb3", "결장 변수보다 코트 위 외곽 슛 컨디션과 수비 리바운드 장악력이 오늘 경기 승패의 결정적 열쇠가 될 것입니다."),
            ("nba_fb4", "30팀 순위상 드러난 공수 상성이 실전에서도 그대로 이어질지, 초반 외곽 수비 대응을 눈여겨보시기 바랍니다."),
        ]
        nba_closers.extend(nba_fb[idx % len(nba_fb):] + nba_fb[:idx % len(nba_fb)])
        s5 = _pick_unique_closer(nba_closers, used_closers)

        def fmt_rk(val, suffix, rk):
            if val is None:
                return "-"
            r_txt = f" ({rk}위)" if rk else ""
            return f"{val:.1f}{suffix}{r_txt}"

        card3_badge = f"총점 {m.get('total_line', '-')} · {ou_label}" if ou_label else f"총점 {m.get('total_line', '-')}"
        hero_cards = [
            {
                "title": "슈팅 공격 (eFG% · 순위)",
                "h_val": fmt_rk(efg_h, "%", rk_h.get("efg")),
                "a_val": fmt_rk(efg_a, "%", rk_a.get("efg")),
                "sub": "상대 허용 OPP eFG%",
                "sub_prefix": "허용 ",
                "sub_col": ROSE,
                "h_sub": fmt_rk(opp_efg_h, "%", rk_h.get("opp_efg")),
                "a_sub": fmt_rk(opp_efg_a, "%", rk_a.get("opp_efg")),
                "badge": "슈팅 공수",
                "badge_bg": BLUE_BG, "badge_fg": BLUE,
            },
            {
                "title": "3점 화력 (3P% · 순위)",
                "h_val": fmt_rk(tp_h, "%", rk_h.get("tp_pct")),
                "a_val": fmt_rk(tp_a, "%", rk_a.get("tp_pct")),
                "sub": "상대 3점 허용 OPP 3P%",
                "sub_prefix": "허용 ",
                "sub_col": ROSE,
                "h_sub": fmt_rk(opp_tp_h, "%", rk_h.get("opp_tp_pct")),
                "a_sub": fmt_rk(opp_tp_a, "%", rk_a.get("opp_tp_pct")),
                "badge": "외곽 충돌",
                "badge_bg": AMBER_BG, "badge_fg": YELLOW,
            },
            {
                "title": "순효율 마진 (NetRtg)",
                "h_val": f"{net_h:+.1f}" + (f" ({rk_h['netrtg']}위)" if rk_h.get("netrtg") else ""),
                "a_val": f"{net_a:+.1f}" + (f" ({rk_a['netrtg']}위)" if rk_a.get("netrtg") else ""),
                "sub": "경기 속도 (Pace)",
                "sub_prefix": "속도 ",
                "sub_col": (125, 211, 252),
                "h_sub": fmt_rk(pace_h, "", rk_h.get("pace")),
                "a_sub": fmt_rk(pace_a, "", rk_a.get("pace")),
                "badge": card3_badge,
                "badge_bg": AMBER_BG if ou_pattern == "high" else (BLUE_BG if ou_pattern == "low" else EMERALD_BG),
                "badge_fg": YELLOW if ou_pattern == "high" else (BLUE if ou_pattern == "low" else EMERALD),
            },
        ]

        risk_chips = [fat_str, f"결장 홈 {len(inj_h)} · 원정 {len(inj_a)}"]
        if ou_label:
            risk_chips.append(f"AI {ou_label}")
        elif l10_edge_team:
            risk_chips.append(f"10G {l10_edge_team} 우세 ({l10_h_str} vs {l10_a_str})")
        else:
            risk_chips.append(f"시장-AI {gap:.1f}%p 차")

        mid_extra = f" · {ou_label}" if ou_label else ""
        return {
            "sport": "nba",
            "ko_h": ko_h, "ko_a": ko_a, "time": hhmm, "date_full": t_str.split(" ")[0],
            "league": "NBA",
            "logo_h": m.get("logo_h"), "logo_a": m.get("logo_a"),
            "rec_h": m.get("stand_h", ""), "rec_a": m.get("stand_a", ""),
            "shin_h": shin_h, "shin_a": shin_a, "mod_h": mod_h, "mod_a": mod_a,
            "mid_line": f"예상 {m.get('proj_h', '-')} : {m.get('proj_a', '-')} · 총점 {m.get('total_line', '-')}{mid_extra}",
            "ou_pattern": ou_pattern, "ou_label": ou_label,
            "hook_badge": hook_badge,
            "thumb_tag": thumb_tag, "tag_bg": tag_bg, "tag_fg": WHITE, "tag_border": tag_fg,
            "hero_title": "18대 지표 핵심 매치업 · 30팀 리그 순위",
            "hero_cards": hero_cards,
            "risk_chips": risk_chips[:3],
            "gap": gap, "fav_name": fav_name, "fav_shin": fav_shin, "fav_mod": fav_mod,
            "fav_diff": round(fav_mod - fav_shin, 1),
            "efg_h": efg_h, "efg_a": efg_a,
            "efg_rk_h": rk_h.get("efg"), "efg_rk_a": rk_a.get("efg"),
            "opp_efg_h": opp_efg_h, "opp_efg_a": opp_efg_a,
            "opp_efg_rk_h": rk_h.get("opp_efg"), "opp_efg_rk_a": rk_a.get("opp_efg"),
            "tp_h": tp_h, "tp_a": tp_a,
            "tp_rk_h": rk_h.get("tp_pct"), "tp_rk_a": rk_a.get("tp_pct"),
            "opp_tp_h": opp_tp_h, "opp_tp_a": opp_tp_a,
            "opp_tp_rk_h": rk_h.get("opp_tp_pct"), "opp_tp_rk_a": rk_a.get("opp_tp_pct"),
            "net_h": net_h, "net_a": net_a,
            "net_rk_h": rk_h.get("netrtg"), "net_rk_a": rk_a.get("netrtg"),
            "pace_h": pace_h, "pace_a": pace_a,
            "pace_rk_h": rk_h.get("pace"), "pace_rk_a": rk_a.get("pace"),
            "l10_h": l10_h_str, "l10_a": l10_a_str,
            "l10_w_h": l10_w_h, "l10_w_a": l10_w_a,
            "inj_h_cnt": len(inj_h), "inj_a_cnt": len(inj_a),
            "has_fatigue": bool(fat),
            "fat_list": list(fat),
            "fat_str": fat_str,
            "proj_h": proj_h_f, "proj_a": proj_a_f,
            "model_total": model_total,
            "total_line": total_line_f,
            "story_priority": priority,
            "story_type": "gap" if gap >= 6.0 else ("fatigue" if fat else "rank"),
            "script_a": s1,
            "script_b": " ".join([x for x in [s2, s3, s4, s5] if x]),
            "script": f"{s1} {s2} {s3} {s4} {s5}",
        }

    # ==================== SOCCER (최근 5경기 3대 실전 지표 + AI O/U 패턴 배지) ====================
    ht = m.get("home_team") if isinstance(m.get("home_team"), dict) else {}
    at = m.get("away_team") if isinstance(m.get("away_team"), dict) else {}
    ko_h = ht.get("ko") or m.get("home_ko") or ht.get("en") or str(m.get("home", ""))
    ko_a = at.get("ko") or m.get("away_ko") or at.get("en") or str(m.get("away", ""))
    k_str = str(m.get("kickoff_kst") or m.get("time") or "")
    date_full = str(m.get("date_kst") or (k_str.split(" ")[0] if " " in k_str else k_str))
    raw_t = k_str.split(" ")[-1] if " " in k_str else k_str[:5]
    if ":" in raw_t and len(raw_t.split(":")[0]) == 1:
        raw_t = "0" + raw_t

    met = m.get("metrics") or {}
    shin_obj = met.get("shin_fair_prob") or {}
    dc_obj = met.get("dixon_coles") or {}
    xg_obj = met.get("xg") or {}
    exp_xg = xg_obj.get("expected_today") or {}
    ppda_obj = met.get("ppda") or {}
    rest_obj = met.get("rest") or {}
    elo_obj = met.get("club_elo") or {}
    psxg_obj = met.get("gk_psxg") or met.get("goalkeeper_psxg") or met.get("psxg") or {}
    ce_obj = m.get("counter_exposure") or {}
    ce_h = (ce_obj.get("home") or {}).get("grade_ko", "보통")
    ce_a = (ce_obj.get("away") or {}).get("grade_ko", "보통")
    vol_obj = m.get("volatility_alert") or {}
    vol_badge = vol_obj.get("badge_label_ko") or ""
    vol_reasons = vol_obj.get("reasons_ko") or vol_obj.get("factors") or []

    shin_h = float(shin_obj.get("home") or m.get("shin_h") or 33.3)
    shin_d = float(shin_obj.get("draw") or 25.0)
    shin_a = float(shin_obj.get("away") or m.get("shin_a") or 33.3)
    mod_h = float(dc_obj.get("home") or m.get("dc_h") or shin_h)
    mod_d = float(dc_obj.get("draw") or 25.0)
    mod_a = float(dc_obj.get("away") or m.get("dc_a") or shin_a)

    # v4.5 축구 AI 다득점/저득점 패턴 배지
    ou_pattern = str(dc_obj.get("ou_pattern") or m.get("ou_pattern") or "").strip().lower()
    ou_label = "다득점 패턴" if ou_pattern == "high" else ("저득점 패턴" if ou_pattern == "low" else "")

    if shin_h >= shin_a:
        fav_name, fav_shin, fav_mod = ko_h, shin_h, mod_h
    else:
        fav_name, fav_shin, fav_mod = ko_a, shin_a, mod_a
    gap = round(abs(fav_shin - fav_mod), 1)
    fav_diff = round(fav_mod - fav_shin, 1)

    raw_lg = str(m.get("league") or "유럽축구")
    lg_map = {
        "La Liga - Spain": "라리가", "La Liga": "라리가",
        "Premier League": "EPL", "EPL": "EPL",
        "Bundesliga": "분데스리가", "Serie A": "세리에A",
        "Serie A - Italy": "세리에A", "Ligue 1": "리그1", "UCL": "UCL",
    }
    lg = lg_map.get(raw_lg, raw_lg)
    over25 = dc_obj.get("over_2_5", "-")

    r5 = (m.get("metrics") or {}).get("recent_5g") or m.get("recent_5g") or {}
    r5_h = _extract_r5_side(r5, "home")
    r5_a = _extract_r5_side(r5, "away")
    has_r5 = bool(r5_h and r5_a and (
        (r5_h["sot"] is not None and r5_a["sot"] is not None) or
        (r5_h["xg"] is not None and r5_a["xg"] is not None) or
        (r5_h["pts"] is not None and r5_a["pts"] is not None)
    ))

    luck_h_lbl, luck_h_bg, luck_h_fg = ("실력대로", CARD_SUB, SUB_TXT)
    luck_a_lbl, luck_a_bg, luck_a_fg = ("실력대로", CARD_SUB, SUB_TXT)
    r5_story_short = ""
    r5_chip = ""
    r5_priority = 0

    sot_h = sota_h = sot_a = sota_a = 0.0
    xg5_h = xga5_h = xg5_a = xga5_a = 0.0
    pts_h = xpts_h = pts_a = xpts_a = 0.0
    diff_h = diff_a = 0.0

    if has_r5:
        sot_h = r5_h["sot"] if r5_h["sot"] is not None else 0.0
        sota_h = r5_h["sota"] if r5_h["sota"] is not None else 0.0
        sot_a = r5_a["sot"] if r5_a["sot"] is not None else 0.0
        sota_a = r5_a["sota"] if r5_a["sota"] is not None else 0.0
        xg5_h = r5_h["xg"] if r5_h["xg"] is not None else 0.0
        xga5_h = r5_h["xga"] if r5_h["xga"] is not None else 0.0
        xg5_a = r5_a["xg"] if r5_a["xg"] is not None else 0.0
        xga5_a = r5_a["xga"] if r5_a["xga"] is not None else 0.0
        pts_h = r5_h["pts"] if r5_h["pts"] is not None else 0.0
        xpts_h = r5_h["xpts"] if r5_h["xpts"] is not None else 0.0
        pts_a = r5_a["pts"] if r5_a["pts"] is not None else 0.0
        xpts_a = r5_a["xpts"] if r5_a["xpts"] is not None else 0.0

        luck_h_lbl, luck_h_bg, luck_h_fg = _judge_r5_luck(r5_h["pts"], r5_h["xpts"])
        luck_a_lbl, luck_a_bg, luck_a_fg = _judge_r5_luck(r5_a["pts"], r5_a["xpts"])

        sot_net_h = sot_h - sota_h
        sot_net_a = sot_a - sota_a
        xg_net_h = xg5_h - xga5_h
        xg_net_a = xg5_a - xga5_a
        sot_win_team = ko_h if sot_net_h >= sot_net_a else ko_a
        xg_win_team = ko_h if xg_net_h >= xg_net_a else ko_a
        sot_win = f"{sot_win_team} 우세"
        xg_win = f"{xg_win_team} 우세"

        diff_h = round(pts_h - xpts_h, 1) if (r5_h["pts"] is not None and r5_h["xpts"] is not None) else 0.0
        diff_a = round(pts_a - xpts_a, 1) if (r5_a["pts"] is not None and r5_a["xpts"] is not None) else 0.0

        if diff_h <= -1.8:
            r5_story_short = f"{ko_h} 5G 불운·반등"
            r5_chip = f"5G {ko_h} 불운·반등 ({diff_h:+.1f}점)"
            r5_priority = 94
        elif diff_a <= -1.8:
            r5_story_short = f"{ko_a} 5G 불운·반등"
            r5_chip = f"5G {ko_a} 불운·반등 ({diff_a:+.1f}점)"
            r5_priority = 94
        elif diff_h >= 1.8:
            r5_story_short = f"{ko_h} 5G 거품 주의"
            r5_chip = f"5G {ko_h} 거품 주의 ({diff_h:+.1f}점)"
            r5_priority = 92
        elif diff_a >= 1.8:
            r5_story_short = f"{ko_a} 5G 거품 주의"
            r5_chip = f"5G {ko_a} 거품 주의 ({diff_a:+.1f}점)"
            r5_priority = 92
        elif abs(xg_net_h - xg_net_a) >= 0.6:
            r5_story_short = f"{xg_win_team} 5G 경기력 압도"
            r5_chip = f"5G {xg_win_team} 기대득실 우세"
            r5_priority = 84
        else:
            r5_story_short = f"5G {sot_win}"
            r5_chip = f"5G 유효슈팅 {sot_win}"
            r5_priority = 68

        pts_badge = luck_h_lbl if abs(diff_h) >= abs(diff_a) else luck_a_lbl
        hero_title = "최근 5경기 실전 경기력 (유효슈팅 · 기대득실 · 승점 거품/불운)"
        hero_cards = [
            {
                "title": "5G 유효슈팅",
                "h_val": f"공격 {sot_h:.1f}  /  허용 {sota_h:.1f}",
                "a_val": f"공격 {sot_a:.1f}  /  허용 {sota_a:.1f}",
                "badge": sot_win,
                "badge_bg": EMERALD_BG if sot_win_team == ko_h else BLUE_BG,
                "badge_fg": WHITE,
                "badge_border": EMERALD if sot_win_team == ko_h else BLUE,
            },
            {
                "title": "5G 기대득실",
                "h_val": f"득점 {xg5_h:.2f}  /  실점 {xga5_h:.2f}",
                "a_val": f"득점 {xg5_a:.2f}  /  실점 {xga5_a:.2f}",
                "badge": xg_win,
                "badge_bg": EMERALD_BG if xg_win_team == ko_h else BLUE_BG,
                "badge_fg": WHITE,
                "badge_border": EMERALD if xg_win_team == ko_h else BLUE,
            },
            {
                "title": "5G 승점 vs 기대",
                "h_val": f"{pts_h:.0f}점 (기대 {xpts_h:.1f})",
                "a_val": f"{pts_a:.0f}점 (기대 {xpts_a:.1f})",
                "h_tag": luck_h_lbl, "h_tag_col": luck_h_fg,
                "a_tag": luck_a_lbl, "a_tag_col": luck_a_fg,
                "badge": pts_badge,
                "badge_bg": EMERALD_BG if "반등" in pts_badge else (AMBER_BG if ("거품" in pts_badge or "과열" in pts_badge) else BLUE_BG),
                "badge_fg": WHITE,
                "badge_border": EMERALD if "반등" in pts_badge else (AMBER_BORDER if ("거품" in pts_badge or "과열" in pts_badge) else BLUE),
            },
        ]
    else:
        ps_h_f = _safe_float(psxg_obj.get("home"), 0.0)
        ps_a_f = _safe_float(psxg_obj.get("away"), 0.0)
        r5_story_short = f"AI {gap:.1f}%p 괴리" if gap >= 4.0 else f"예상 xG {exp_xg.get('home', '-')}:{exp_xg.get('away', '-')}"
        r5_chip = f"압박 PPDA {ppda_obj.get('home', '-')} vs {ppda_obj.get('away', '-')}"
        hero_title = "핵심 18대 지표 · 찬스 창출 & 수비·골키퍼 상성"
        ov_badge = f"2.5오버 {over25}% · {ou_label}" if ou_label else f"2.5오버 {over25}%"
        hero_cards = [
            {
                "title": "오늘 AI 예상 xG",
                "h_val": f"{exp_xg.get('home', '-')}골",
                "a_val": f"{exp_xg.get('away', '-')}골",
                "badge": ov_badge,
                "badge_bg": BLUE_BG, "badge_fg": WHITE, "badge_border": BLUE,
            },
            {
                "title": "전방 압박 (PPDA)",
                "h_val": f"{ppda_obj.get('home', '-')}",
                "a_val": f"{ppda_obj.get('away', '-')}",
                "badge": "낮을수록 강함",
                "badge_bg": EMERALD_BG, "badge_fg": WHITE, "badge_border": EMERALD,
            },
            {
                "title": "골키퍼 선방 & 역습",
                "h_val": f"PSxG {ps_h_f:+.2f} · {ce_h}",
                "a_val": f"PSxG {ps_a_f:+.2f} · {ce_a}",
                "badge": vol_badge or "수비 상성",
                "badge_bg": AMBER_BG if vol_badge else BLUE_BG,
                "badge_fg": WHITE,
                "badge_border": AMBER_BORDER if vol_badge else BLUE,
            },
        ]

    is_lopsided = (fav_shin >= 65.0 and abs(mod_h - mod_a) >= 25.0)
    if r5_priority >= 90:
        hook_badge = f"★ {r5_story_short} · 최근 5G 반전 체크"
        thumb_tag = r5_story_short
        tag_bg = EMERALD_BG if "반등" in r5_story_short else AMBER_BG
        tag_fg = WHITE
        tag_border = EMERALD if "반등" in r5_story_short else AMBER_BORDER
        priority = r5_priority + (6 if not is_lopsided else 0)
        story_type = "luck"
    elif gap >= 6.0 and not is_lopsided:
        hook_badge = f"▲ 시장 {fav_shin:.0f}% vs AI {fav_mod:.0f}% ({fav_diff:+.1f}%p 시각 차)"
        thumb_tag = f"AI {fav_diff:+.0f}%p 시각 차"
        tag_bg, tag_fg, tag_border = AMBER_BG, WHITE, AMBER_BORDER
        priority = 93
        story_type = "gap"
    elif vol_badge:
        hook_badge = f"▲ {vol_badge} · {r5_story_short}"
        thumb_tag = vol_badge
        tag_bg, tag_fg, tag_border = AMBER_BG, WHITE, AMBER_BORDER
        priority = 86
        story_type = "vol"
    else:
        hook_badge = f"● {r5_story_short} · {lg}"
        thumb_tag = r5_story_short
        tag_bg, tag_fg, tag_border = BLUE_BG, WHITE, BLUE
        priority = max(r5_priority, 58)
        story_type = "form"

    # 5문장 심층 스토리 나레이션
    if gap >= 5.0 and fav_diff < 0 and not is_lopsided:
        s1 = (
            f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}의 대결은 시장과 AI의 판단이 엇갈리는 흥미로운 매치업입니다. "
            f"시장은 {tts_clean(fav_name)} 승률을 {fav_shin:.0f}퍼센트로 보지만, AI 모델은 {fav_mod:.0f}퍼센트로 {gap:.1f}퍼센트포인트 낮춰 잡아 주의가 필요합니다."
        )
    elif gap >= 5.0 and fav_diff > 0 and not is_lopsided:
        s1 = (
            f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, AI 모델이 시장보다 {tts_clean(fav_name)}의 승리 가능성을 "
            f"{gap:.1f}퍼센트포인트 더 높게 평가한 주목 매치업입니다."
        )
    elif is_lopsided:
        s1 = (
            f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 객관적인 전력 지수에서는 {tts_clean(fav_name)} 쪽 우세가 뚜렷하지만 "
            f"최근 5경기 세부 지표에서 반드시 짚고 넘어가야 할 흐름이 잡힌 경기입니다."
        )
    elif abs(shin_h - shin_a) <= 12.0:
        s1 = (
            f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시장과 AI 모두 어느 한쪽 손을 쉽게 들지 못할 만큼 "
            f"전력 균형이 팽팽하게 맞서는 승부입니다."
        )
    else:
        s1 = (
            f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 이름값이나 순위표보다 최근 5경기 실전 경기력이 "
            f"승부의 방향을 결정할 핵심 매치업입니다."
        )

    if has_r5:
        sot_net_h = sot_h - sota_h
        sot_net_a = sot_a - sota_a
        sot_lead = ko_h if sot_net_h >= sot_net_a else ko_a
        xg_net_h = xg5_h - xga5_h
        xg_net_a = xg5_a - xga5_a
        xg_lead = ko_h if xg_net_h >= xg_net_a else ko_a

        if abs(sot_net_h - sot_net_a) >= 1.5:
            s2 = (
                f"먼저 최근 5경기 유효슈팅을 보면 {eun_neun(tts_clean(ko_h))} 경기당 {sot_h:.1f}개 공격에 {sota_h:.1f}개를 허용한 반면, "
                f"{eun_neun(tts_clean(ko_a))} {sot_a:.1f}개 공격에 허용은 {sota_a:.1f}개로 {tts_clean(sot_lead)} 쪽 슈팅 장악력이 확실히 앞섭니다."
            )
        else:
            s2 = (
                f"먼저 최근 5경기 유효슈팅 흐름은 {i_ga(tts_clean(ko_h))} 공격 {sot_h:.1f}개, 허용 {sota_h:.1f}개, "
                f"{i_ga(tts_clean(ko_a))} 공격 {sot_a:.1f}개, 허용 {sota_a:.1f}개로 두 팀이 치열하게 슈팅을 주고받는 양상입니다."
            )

        exp_h_v = exp_xg.get("home", "-")
        exp_a_v = exp_xg.get("away", "-")
        if abs(xg_net_h - xg_net_a) >= 0.45:
            s3 = (
                f"슈팅의 질을 보여주는 최근 5경기 기대득실에서도 {tts_clean(ko_h)} {xg5_h:.2f} 대 {xga5_h:.2f}, "
                f"{tts_clean(ko_a)} {xg5_a:.2f} 대 {xga5_a:.2f}로 {i_ga(tts_clean(xg_lead))} 공수 밸런스에서 우위를 점하고 있으며, "
                f"오늘 AI 예상 기대득점 역시 {exp_h_v} 대 {exp_a_v}로 산출됐습니다."
            )
        else:
            s3 = (
                f"최근 5경기 기대득실 역시 {tts_clean(ko_h)} {xg5_h:.2f} 대 {xga5_h:.2f}, "
                f"{tts_clean(ko_a)} {xg5_a:.2f} 대 {xga5_a:.2f}로 팽팽한 흐름을 보이며, "
                f"오늘 AI 예상 기대득점도 {exp_h_v} 대 {exp_a_v}로 엇비슷하게 형성돼 있습니다."
            )

        if diff_h <= -1.5:
            s4 = (
                f"가장 눈여겨볼 대목은 승점과 기대승점의 격차인데요, {eun_neun(tts_clean(ko_h))} 최근 5경기 실제 승점이 {pts_h:.0f}점에 그쳤지만 "
                f"기대승점은 {xpts_h:.1f}점으로 내용 대비 운이 크게 따르지 않았던 전형적인 반등 후보 구간입니다."
            )
        elif diff_a <= -1.5:
            s4 = (
                f"특히 승점 대비 기대승점을 까보면 {eun_neun(tts_clean(ko_a))} 실제 승점이 {pts_a:.0f}점이지만 기대승점은 {xpts_a:.1f}점에 달해, "
                f"경기 내용에 비해 승점을 덜 챙긴 불운 반등 구간에 들어와 있습니다."
            )
        elif diff_h >= 1.5:
            s4 = (
                f"반면 승점과 기대승점을 비교하면 {eun_neun(tts_clean(ko_h))} 최근 5경기에서 실제 승점 {pts_h:.0f}점을 챙겼지만 "
                f"기대승점은 {xpts_h:.1f}점에 머물러, 결과에 거품이 낀 과열 주의 신호가 켜졌습니다."
            )
        elif diff_a >= 1.5:
            s4 = (
                f"주목할 점은 {tts_clean(ko_a)}의 최근 5경기 실제 승점이 {pts_a:.0f}점으로 높지만 기대승점은 {xpts_a:.1f}점에 불과해, "
                f"수치상 과열 거품이 빠질 수 있는 경계 구간에 걸려 있다는 점입니다."
            )
        else:
            s4 = (
                f"최근 5경기 실제 승점과 기대승점은 {tts_clean(ko_h)} {pts_h:.0f}점 대 기대 {xpts_h:.1f}점, "
                f"{tts_clean(ko_a)} {pts_a:.0f}점 대 기대 {xpts_a:.1f}점으로 두 팀 모두 큰 거품이나 불운 없이 실력대로 성적을 내고 있습니다."
            )
    else:
        s2 = f"오늘 AI 모델이 계산한 예상 기대득점은 {tts_clean(ko_h)} {exp_xg.get('home', 0)}골 대 {tts_clean(ko_a)} {exp_xg.get('away', 0)}골로 공격 화력 차이가 뚜렷하게 반영됐습니다."
        s3 = f"전방 압박 강도 지표인 PPDA는 {ppda_obj.get('home', '-')} 대 {ppda_obj.get('away', '-')}로, 중원 압박과 빌드업 싸움에서 경기 템포가 갈릴 전망입니다."
        s4 = f"수비 라인 역습 노출 등급은 {tts_clean(ko_h)} {ce_h}, {tts_clean(ko_a)} {ce_a}로 나타나 뒷공간 관리와 전환 수비 완성도가 중요합니다."

    # 문장 5: 경기별 고유 전술·변수 마무리 (v4.5 AI 다득점/저득점 패턴 배지 반영!)
    rh = _safe_float(rest_obj.get("home_hours"), 120.0)
    ra = _safe_float(rest_obj.get("away_hours"), 120.0)
    ps_h = _safe_float(psxg_obj.get("home"), 0.0)
    ps_a = _safe_float(psxg_obj.get("away"), 0.0)
    ppda_h = _safe_float(ppda_obj.get("home"), None)
    ppda_a = _safe_float(ppda_obj.get("away"), None)
    ov_val = _safe_float(over25, 50.0)

    closers = []
    if vol_badge and vol_reasons:
        closers.append((f"vol_{idx}", f"여기에 6축 변수 경보에서 {tts_clean(str(vol_reasons[0]))} 신호까지 포착된 만큼, 경기 직전 최종 선발 라인업과 컨디션 변화를 꼭 확인하시기 바랍니다."))
    if ou_pattern == "high":
        closers.append((f"ou_high_{idx}", f"특히 AI 모델에서 다득점 패턴 신호가 켜지며 2.5골 오버 확률이 {ov_val:.0f}퍼센트로 높게 잡힌 만큼, 양 팀이 공격적으로 부딪히는 화끈한 다득점 공방전이 기대됩니다."))
    elif ou_pattern == "low":
        closers.append((f"ou_low_{idx}", f"특히 AI 모델에서 저득점 패턴 신호가 포착돼 2.5골 언더 흐름이 뚜렷한 만큼, 작은 수비 실수 하나가 승패를 가르는 팽팽한 한 골 싸움이 예상됩니다."))
    if rh < 78 or ra < 78:
        tired = ko_h if rh < ra else ko_a
        t_hr = min(rh, ra)
        closers.append(("rest", f"특히 {i_ga(tts_clean(tired))} 직전 경기 후 {t_hr:.0f}시간 만의 짧은 휴식으로 나서는 일정이라, 후반 60분 이후 체력 저하가 승부를 가를 결정적 변수입니다."))
    if abs(ps_h) >= 0.12 or abs(ps_a) >= 0.12:
        gk_t = ko_h if abs(ps_h) >= abs(ps_a) else ko_a
        gk_v = ps_h if abs(ps_h) >= abs(ps_a) else ps_a
        if gk_v > 0:
            closers.append(("psxg_pos", f"마지막으로 {tts_clean(gk_t)} 골키퍼의 선방 지표가 플러스 {gk_v:.2f}골로 든든하게 버티고 있어, 막판 한 골 승부에서 결정적 변수가 될 수 있습니다."))
        else:
            closers.append(("psxg_neg", f"마지막으로 {tts_clean(gk_t)} 골키퍼의 선방 지표가 마이너스 {abs(gk_v):.2f}골로 흔들리고 있어, 유효슈팅을 내줄 때 실점 리스크가 크다는 점을 기억해 두세요."))
    if ce_h == "위험" or ce_a == "위험":
        risk_t = ko_h if ce_h == "위험" else ko_a
        closers.append(("counter", f"수비 라인이 높은 {tts_clean(risk_t)} 쪽 역습 노출 경고가 잡혀 있는 만큼, 상대의 빠른 역습 전환을 막아내느냐가 오늘 경기의 최대 승부처입니다."))
    if ppda_h is not None and ppda_a is not None and abs(ppda_h - ppda_a) >= 2.0:
        press_t = ko_h if ppda_h < ppda_a else ko_a
        closers.append(("ppda", f"전방 압박 지수에서 {i_ga(tts_clean(press_t))} 훨씬 강한 압박을 구사하고 있어, 전반 초반 상대 빌드업을 얼마나 효과적으로 끊어내느냐가 핵심 관전 포인트입니다."))
    if ov_val >= 55.0:
        closers.append(("over25", f"AI 모델이 2.5골 오버 확률을 {ov_val:.0f}퍼센트로 높게 보고 있는 만큼, 양 팀이 공격적으로 부딪히는 화끈한 다득점 공방전이 기대됩니다."))
    elif ov_val <= 45.0:
        closers.append(("under25", "AI 모델이 2.5골 언더 흐름을 강하게 점치고 있어, 작은 수비 실수 하나가 승패를 가르는 팽팽한 한 골 싸움이 예상됩니다."))

    fallback_pool = [
        ("fb_0", "결국 최근 5경기에서 쌓아 올린 슈팅 효율과 찬스 마무리 집중력이 오늘 90분 승부의 향방을 가를 핵심 열쇠입니다."),
        ("fb_1", "초반 선제골이 어느 쪽에서 먼저 터지느냐에 따라 최근 5경기 흐름이 그대로 굳어질지, 반전이 일어날지 지켜보시기 바랍니다."),
        ("fb_2", "순위표 이미지보다 최근 5경기 실전 데이터가 훨씬 정직하게 말해주는 경기인 만큼, 전반 슈팅 템포와 점유율 균형을 눈여겨보세요."),
        ("fb_3", "양 팀의 최근 5경기 공격 전개와 실점 억제력이 정면으로 맞부딪히는 만큼, 세트피스와 세컨드볼 집중력이 승패를 좌우할 전망입니다."),
        ("fb_4", "데이터상 최근 5경기 실전 폼의 미세한 차이가 후반 승부처 결정력으로 이어질지 확인하는 것이 오늘 경기의 백미입니다."),
    ]
    closers.extend(fallback_pool[idx % len(fallback_pool):] + fallback_pool[:idx % len(fallback_pool)])
    s5 = _pick_unique_closer(closers, used_closers)

    risk_chips = []
    if vol_badge:
        risk_chips.append(vol_badge)
    if ou_label:
        risk_chips.append(f"AI {ou_label} (2.5오버 {over25}%)")
    if r5_chip:
        risk_chips.append(r5_chip)
    if rh < 78 or ra < 78:
        risk_chips.append(f"피로 변수({ko_h if rh < ra else ko_a} {min(rh, ra):.0f}h)")
    elif ce_h == "위험" or ce_a == "위험":
        risk_chips.append(f"역습 위험({ko_h if ce_h == '위험' else ko_a})")
    else:
        risk_chips.append(f"2.5오버 {over25}%")
    if len(risk_chips) < 3:
        risk_chips.append(f"AI-시장 {gap:.1f}%p 차")

    mid_extra = f" · {ou_label}" if ou_label else ""
    return {
        "sport": "soccer",
        "ko_h": ko_h, "ko_a": ko_a, "en_h": ht.get("en") or "", "en_a": at.get("en") or "", "elo_h": elo_obj.get("home"), "elo_a": elo_obj.get("away"), "over25": over25, "time": raw_t, "date_full": date_full,
        "league": lg,
        "logo_h": m.get("logo_h") or _resolve_soccer_logo_url(ht.get("en") or ""),
        "logo_a": m.get("logo_a") or _resolve_soccer_logo_url(at.get("en") or ""),
        "rec_h": f"Elo {elo_obj.get('home', '-')}", "rec_a": f"Elo {elo_obj.get('away', '-')}",
        "shin_h": shin_h, "shin_d": shin_d, "shin_a": shin_a,
        "mod_h": mod_h, "mod_d": mod_d, "mod_a": mod_a,
        "mid_line": f"예상 xG {exp_xg.get('home', '-')} : {exp_xg.get('away', '-')}{mid_extra}",
        "ou_pattern": ou_pattern, "ou_label": ou_label,
        "hook_badge": hook_badge,
        "thumb_tag": thumb_tag, "tag_bg": tag_bg, "tag_fg": WHITE, "tag_border": tag_border,
        "hero_title": hero_title,
        "hero_cards": hero_cards,
        "risk_chips": risk_chips[:3],
        "gap": gap, "fav_name": fav_name, "fav_shin": fav_shin, "fav_mod": fav_mod, "fav_diff": fav_diff,
        "r5_story_short": r5_story_short,
        "has_r5": has_r5,
        "r5_pts_h": pts_h, "r5_xpts_h": xpts_h, "r5_diff_h": diff_h,
        "r5_pts_a": pts_a, "r5_xpts_a": xpts_a, "r5_diff_a": diff_a,
        "r5_sot_h": sot_h, "r5_sota_h": sota_h, "r5_sot_a": sot_a, "r5_sota_a": sota_a,
        "r5_xg_h": xg5_h, "r5_xga_h": xga5_h, "r5_xg_a": xg5_a, "r5_xga_a": xga5_a,
        "story_priority": priority,
        "story_type": story_type,
        "script_a": s1,
        "script_b": " ".join([x for x in [s2, s3, s4, s5] if x]),
        "script": f"{s1} {s2} {s3} {s4} {s5}",
    }


# ==================== v5.2 CORE-POINT SYNTHESIS ENGINE (승률 강도 100% 정확 + '대' 제거 자연 발음 + 화면 일치) ====================
def _format_risk_phrase(r_txt):
    """'변수 경고 변수가' 같은 단어 중복을 막고 자연스러운 방송 구문으로 정리"""
    r = _clean_ui_text(r_txt).strip()
    if not r:
        return ""
    r = r.replace("(", ", ").replace(")", "")
    if "변수" in r:
        return f"{r} 신호가"
    return f"{r} 변수가"


def _analyze_match_core(g, idx):
    """각 경기에서 시청자가 가장 먼저 봐야 할 핵심 포인트 1~2개를 추출하고,
    Slide A(승률·전력·변수)와 Slide B(최근 5G 실전 지표 / NBA 공수 매치업 + 핵심 정리)를
    화면 내용과 100% 일치하게 분리하여 풍성한 비반복 해설 대본을 생성."""
    ko_h, ko_a = g["ko_h"], g["ko_a"]
    sh_h, sh_a = float(g.get("shin_h") or 50), float(g.get("shin_a") or 50)
    md_h, md_a = float(g.get("mod_h") or sh_h), float(g.get("mod_a") or sh_a)
    gap = float(g.get("gap") or 0.0)
    win_diff = abs(md_h - md_a)

    # AI 모델 기준 우세 팀과 시장 기준 우세 팀을 명확히 구분 (브레스트 39% vs 마르세유 35% 오류 차단)
    ai_fav_name = ko_h if md_h >= md_a else ko_a
    ai_dog_name = ko_a if ai_fav_name == ko_h else ko_h
    ai_fav_mod = max(md_h, md_a)
    ai_dog_mod = min(md_h, md_a)

    fav_name = g.get("fav_name") or ai_fav_name
    fav_shin = float(g.get("fav_shin") or (sh_h if fav_name == ko_h else sh_a))
    fav_mod = float(g.get("fav_mod") or (md_h if fav_name == ko_h else md_a))
    fav_diff = float(g.get("fav_diff") or (fav_mod - fav_shin))

    ou_pat = g.get("ou_pattern") or ""
    ou_lbl = g.get("ou_label") or ""
    risks = [_clean_ui_text(c) for c in (g.get("risk_chips") or []) if _clean_ui_text(c)]
    mid_clean = _clean_ui_text(g.get("mid_line", ""))

    # 실제 AI 승률 격차 기반의 4단계 전력 판정 (2지선다 NBA와 3지선다 축구 임계치 분리)
    if g["sport"] == "nba":
        if ai_fav_mod >= 68.0:
            tier = "DOMINANT"
        elif ai_fav_mod >= 58.0:
            tier = "CLEAR_EDGE"
        elif ai_fav_mod < 54.0:
            tier = "TIGHT_CLASH"
        else:
            tier = "SLIGHT_EDGE"
    else:
        if ai_fav_mod >= 65.0 or win_diff >= 40.0:
            tier = "DOMINANT"
        elif ai_fav_mod >= 50.0 or win_diff >= 20.0:
            tier = "CLEAR_EDGE"
        elif win_diff <= 12.0 and ai_fav_mod < 48.0:
            tier = "TIGHT_CLASH"
        else:
            tier = "SLIGHT_EDGE"

    signals = []
    if g["sport"] == "soccer":
        dh = float(g.get("r5_diff_h") or 0.0)
        da = float(g.get("r5_diff_a") or 0.0)
        pts_h, xpts_h = float(g.get("r5_pts_h") or 0.0), float(g.get("r5_xpts_h") or 0.0)
        pts_a, xpts_a = float(g.get("r5_pts_a") or 0.0), float(g.get("r5_xpts_a") or 0.0)
        sot_h, sota_h = float(g.get("r5_sot_h") or 0.0), float(g.get("r5_sota_h") or 0.0)
        sot_a, sota_a = float(g.get("r5_sot_a") or 0.0), float(g.get("r5_sota_a") or 0.0)
        xg_h, xga_h = float(g.get("r5_xg_h") or 0.0), float(g.get("r5_xga_h") or 0.0)
        xg_a, xga_a = float(g.get("r5_xg_a") or 0.0), float(g.get("r5_xga_a") or 0.0)
        has_r5 = bool(g.get("has_r5"))
        elo_h = _safe_float(g.get("elo_h"))
        elo_a = _safe_float(g.get("elo_a"))

        if gap >= 5.5:
            signals.append((gap * 2.2, "MARKET_AI_GAP", f"시장({fav_shin:.0f}%) vs AI({fav_mod:.0f}%) {gap:.1f}%p 시각 차"))
        if has_r5 and max(abs(dh), abs(da)) >= 2.2:
            if abs(dh) >= abs(da):
                kind = "거품 주의" if dh > 0 else "불운 반등"
                signals.append((abs(dh) * 4.0, "R5_LUCK", f"{ko_h} 5G 승점 {pts_h:.0f} vs 기대 {xpts_h:.1f} ({kind})"))
            else:
                kind = "거품 주의" if da > 0 else "불운 반등"
                signals.append((abs(da) * 4.0, "R5_LUCK", f"{ko_a} 5G 승점 {pts_a:.0f} vs 기대 {xpts_a:.1f} ({kind})"))
        if ou_pat in ("high", "low"):
            signals.append((9.5, "OU_PATTERN", f"AI {ou_lbl} 포착 ({mid_clean})"))
        if any(("피로" in r or "역습" in r or "변수" in r or "강수" in r) for r in risks):
            r_top = next((r for r in risks if any(k in r for k in ("피로", "역습", "변수", "강수"))), risks[0])
            signals.append((8.0, "VOLATILITY", f"핵심 변수: {r_top}"))
        if tier == "DOMINANT":
            signals.append((7.8, "DOMINANT", f"{ai_fav_name} AI 승률 {ai_fav_mod:.0f}% 압도적 우세"))
        elif tier == "CLEAR_EDGE":
            signals.append((7.2, "CLEAR_EDGE", f"{ai_fav_name} AI 승률 {ai_fav_mod:.0f}% 뚜렷한 우세"))
        elif tier == "TIGHT_CLASH":
            signals.append((7.0, "TIGHT_CLASH", f"홈 {md_h:.0f}% vs 원정 {md_a:.0f}% 팽팽한 박빙 접전"))
        else:
            signals.append((6.5, "SLIGHT_EDGE", f"{ai_fav_name} AI 승률 {ai_fav_mod:.0f}% 근소 우세"))

        signals.sort(key=lambda x: x[0], reverse=True)
        primary = signals[0][1]
        top_summary = signals[0][2]

        # 경기별 1줄 핵심 배너 (Slide B 하단 표시)
        if primary == "MARKET_AI_GAP":
            direction = "더 높게" if fav_diff > 0 else "더 신중하게"
            core_takeaway = f"시장-AI {gap:.1f}%p 시각 차 · AI는 {fav_name} 승률을 {direction} 평가"
        elif primary == "R5_LUCK":
            t_nm, t_p, t_xp, t_d = (ko_h, pts_h, xpts_h, dh) if abs(dh) >= abs(da) else (ko_a, pts_a, xpts_a, da)
            tag_k = "득점 과열 거품 점검" if t_d > 0 else "결과보다 내용 탄탄·반등 주목"
            core_takeaway = f"최근 5G 착시 경보 · {t_nm} 승점 {t_p:.0f}점 vs 기대 {t_xp:.1f}점 ({tag_k})"
        elif primary == "OU_PATTERN":
            mc = mid_clean.replace(f"· {ou_lbl}", "").strip()
            core_takeaway = f"AI {ou_lbl} 포착 · {mc}"
        elif primary == "VOLATILITY":
            core_takeaway = f"6축 변수 핵심 경기 · {top_summary.replace('핵심 변수: ', '')}"
        elif tier == "DOMINANT":
            core_takeaway = f"{ai_fav_name} 전력 압도(AI {ai_fav_mod:.0f}%) · 최근 5G 내용 일치 여부 점검"
        elif tier == "CLEAR_EDGE":
            core_takeaway = f"{ai_fav_name} 뚜렷한 우세(AI {ai_fav_mod:.0f}%) · 최근 5G 공격·수비 균형 체크"
        elif tier == "TIGHT_CLASH":
            core_takeaway = f"팽팽한 박빙 승부(AI {md_h:.0f}%:{md_a:.0f}%) · 최근 5G 결정력이 승부처"
        else:
            core_takeaway = f"{ai_fav_name} 근소 우세 구도 · 최근 5G 슈팅과 기대득실로 우열 점검"

        # ---- Slide A 대본 (오직 Slide A 화면 내용만, 승률 격차 표현은 무조건 tier 기준 100% 일치, '대' 발음 완전 배제!) ----
        elo_note = ""
        if elo_h is not None and elo_a is not None and abs(elo_h - elo_a) >= 150:
            elo_lead = ko_h if elo_h > elo_a else ko_a
            elo_note = f" 기본 체급인 엘로 레이팅에서도 {i_ga(elo_lead)} {abs(elo_h - elo_a):.0f}점 앞서며 전력 차를 보여줍니다."
        risk_note = ""
        key_risk = next((r for r in risks if any(k in r for k in ("피로", "역습", "변수", "강수"))), "")
        if key_risk:
            risk_note = f" 하단 변수 칩에서는 {_format_risk_phrase(key_risk)} 포착돼 경기 운영에 영향을 줄 수 있습니다."
        elif ou_lbl:
            risk_note = f" 함께 표시된 득점 흐름에서는 AI {ou_lbl}이 잡혀 있어 점수대 변화까지 눈여겨볼 구간입니다."

        # 공통 승률 요약 문구 (항상 실제 숫자 격차에 맞는 표현만 사용!)
        if tier == "DOMINANT":
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 {i_ga(ai_fav_name)} 압도적인 우세를 점한 일방적 구도입니다."
        elif tier == "CLEAR_EDGE":
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 {ai_fav_name} 쪽으로 무게추가 분명하게 기운 승부입니다."
        elif tier == "TIGHT_CLASH":
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 어느 한쪽으로 쉽게 기울지 않는 팽팽한 박빙 승부입니다."
        else:
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 {i_ga(ai_fav_name)} 근소한 우세를 잡은 구도입니다."

        if primary == "MARKET_AI_GAP":
            dir_ko = "더 높게" if fav_diff > 0 else "한 단계 신중하게"
            sa = f"{wa_gwa(ko_h)} {ko_a} 경기는 시장과 AI의 시각이 {gap:.1f}퍼센트포인트나 엇갈린 핵심 매치업입니다. 시장은 {fav_name} 승률을 {fav_shin:.0f}퍼센트로 보지만, AI 모델은 {fav_mod:.0f}퍼센트로 {dir_ko} 평가했습니다.{risk_note}"
        elif primary == "OU_PATTERN":
            sa = f"{wa_gwa(ko_h)} {ko_a} 경기는 승패 구도 못지않게 득점 흐름 시그널이 뚜렷합니다. {win_stmt} 특히 화면의 득점 지표에서 AI {ou_lbl}이 강하게 포착됐습니다."
        elif primary == "VOLATILITY":
            r_clean = top_summary.replace("핵심 변수: ", "")
            sa = f"{wa_gwa(ko_h)} {ko_a} 경기는 단순 승률표보다 하단 현장 변수를 꼭 함께 봐야 할 매치업입니다. {win_stmt} 여기에 {_format_risk_phrase(r_clean)} 핵심 체크포인트로 떠올랐습니다."
        else:
            # R5_LUCK, DOMINANT, CLEAR_EDGE, TIGHT_CLASH, SLIGHT_EDGE 모두 실제 tier에 맞는 win_stmt 사용!
            extra_a = risk_note or elo_note
            if not extra_a and tier == "TIGHT_CLASH":
                extra_a = " 무승부 구간까지 함께 열어두고 세밀한 지표를 따져봐야 할 대결입니다."
            sa = f"{wa_gwa(ko_h)} {ko_a} 경기는 {win_stmt}{extra_a}"

        # ---- Slide B 대본 (오직 Slide B 화면 내용만, '대' 발음 완전 배제 -> '득점 X, 실점 Y' 자연 휴지, 승률 % 절대 반복 금지!) ----
        if has_r5:
            sot_net_h, sot_net_a = sot_h - sota_h, sot_a - sota_a
            xg_net_h, xg_net_a = xg_h - xga_h, xg_a - xga_a
            # 1) 슈팅 & 기대득실 스토리 (어색한 '몇 대 몇' 완전 제거!)
            if abs(sot_net_h - sot_net_a) >= 1.2:
                s_lead = ko_h if sot_net_h > sot_net_a else ko_a
                s_val, sa_val = (sot_h, sota_h) if sot_net_h > sot_net_a else (sot_a, sota_a)
                o_nm = ko_a if s_lead == ko_h else ko_h
                o_val, oa_val = (sot_a, sota_a) if s_lead == ko_h else (sot_h, sota_h)
                b1 = f"최근 5경기 실전 지표를 보면 {eun_neun(s_lead)} 경기당 유효슈팅 {s_val:.1f}개에 허용 {sa_val:.1f}개로 공수 균형이 탄탄한 반면, {eun_neun(o_nm)} 유효슈팅 {o_val:.1f}개에 허용 {oa_val:.1f}개로 밀리는 흐름입니다."
            elif abs(sot_h - sot_a) >= 0.8:
                att_lead = ko_h if sot_h > sot_a else ko_a
                b1 = f"최근 5경기 실전 슈팅에서는 {ko_h} 경기당 유효슈팅 {sot_h:.1f}개, {ko_a} {sot_a:.1f}개로 {i_ga(att_lead)} 공격 빈도에서 앞서고 있으며, 기대득실은 {ko_h} 득점 {xg_h:.2f}, 실점 {xga_h:.2f}, {ko_a} 득점 {xg_a:.2f}, 실점 {xga_a:.2f}입니다."
            else:
                b1 = f"최근 5경기 실전 슈팅에서는 {ko_h} 경기당 유효슈팅 {sot_h:.1f}개, {ko_a} {sot_a:.1f}개로 팽팽하게 맞서고 있으며, 기대득실은 {ko_h} 득점 {xg_h:.2f}, 실점 {xga_h:.2f}, {ko_a} 득점 {xg_a:.2f}, 실점 {xga_a:.2f}입니다."

            # 2) 승점 vs 기대승점 (거품 / 불운 판정) 스토리
            if max(abs(dh), abs(da)) >= 2.0:
                t_nm, t_p, t_xp, t_d = (ko_h, pts_h, xpts_h, dh) if abs(dh) >= abs(da) else (ko_a, pts_a, xpts_a, da)
                if t_d > 0:
                    b2 = f"특히 눈여겨볼 대목은 {t_nm}의 최근 5경기 승점이 {t_p:.0f}점인데 기대승점은 {t_xp:.1f}점에 머물러, 결과 대비 경기 내용에 거품이 끼어 있다는 점입니다."
                    b3 = f"겉보기 연승이나 순위표만 믿기보다, 상대 압박 속에서 실제 찬스 창출력이 유지되는지 초반 경기 흐름을 꼭 점검하시기 바랍니다."
                else:
                    b2 = f"주목할 포인트는 {t_nm}의 최근 5경기 실제 승점이 {t_p:.0f}점에 그쳤지만 기대승점은 {t_xp:.1f}점으로, 경기력 대비 골 운이 유독 따르지 않았다는 점입니다."
                    b3 = f"슈팅과 찬스 생산력이 살아있는 만큼 결정력만 정상 궤도로 돌아오면 언제든 반등할 수 있는 흐름으로 해석됩니다."
            else:
                xg_lead = ko_h if xg_net_h >= xg_net_a else ko_a
                xg_d = abs(xg_net_h - xg_net_a)
                if xg_d >= 0.45:
                    b2 = f"기대득실 마진에서는 {i_ga(xg_lead)} 확실히 앞서고 있으며, 양 팀 모두 실제 승점과 기대승점이 큰 괴리 없이 실력대로 형성돼 있습니다."
                    b3 = f"따라서 착시보다는 최근 5경기 공수 완성도가 높은 {xg_lead} 쪽의 주도권 장악 여부가 이번 경기의 가장 중요한 관전 포인트입니다."
                else:
                    b2 = f"양 팀 모두 최근 5경기 실제 승점과 기대승점이 큰 착시 없이 나란히 움직이고 있어, 기록상 거품이나 극단적 불운은 적습니다."
                    b3 = f"이처럼 최근 5경기 경기력이 고르게 맞물린 경기에서는 초반 선제골과 후반 교체 카드 타이밍이 승부의 결정적 분수령이 됩니다."
            sb = f"{b1} {b2} {b3}"
        else:
            sb = f"이 경기는 최근 5경기 세부 표본이 제한적인 만큼, 컵대회나 로테이션 영향을 감안해 경기 직전 확정 선발 라인업과 주축 공격진 출전 여부를 최우선으로 확인하시기 바랍니다."
    else:
        # NBA v5.4 — 축구 수준 심층 수치 분석 (상투어 0% · 화면 A/B 100% 일치 · 피로/결장 정확 분리 · '대' 발음 0%)
        efg_h, efg_a = _safe_float(g.get("efg_h")), _safe_float(g.get("efg_a"))
        efg_rk_h, efg_rk_a = g.get("efg_rk_h"), g.get("efg_rk_a")
        opp_efg_h, opp_efg_a = _safe_float(g.get("opp_efg_h")), _safe_float(g.get("opp_efg_a"))
        opp_efg_rk_h, opp_efg_rk_a = g.get("opp_efg_rk_h"), g.get("opp_efg_rk_a")
        tp_h, tp_a = _safe_float(g.get("tp_h")), _safe_float(g.get("tp_a"))
        tp_rk_h, tp_rk_a = g.get("tp_rk_h"), g.get("tp_rk_a")
        opp_tp_h, opp_tp_a = _safe_float(g.get("opp_tp_h")), _safe_float(g.get("opp_tp_a"))
        opp_tp_rk_h, opp_tp_rk_a = g.get("opp_tp_rk_h"), g.get("opp_tp_rk_a")
        net_h, net_a = float(g.get("net_h") or 0.0), float(g.get("net_a") or 0.0)
        net_rk_h, net_rk_a = g.get("net_rk_h"), g.get("net_rk_a")
        pace_h, pace_a = float(g.get("pace_h") or 99.5), float(g.get("pace_a") or 99.5)
        pace_rk_h, pace_rk_a = g.get("pace_rk_h"), g.get("pace_rk_a")

        l10_h = g.get("l10_w_h") if g.get("l10_w_h") is not None else _parse_l10_wins(g.get("l10_h"))
        l10_a = g.get("l10_w_a") if g.get("l10_w_a") is not None else _parse_l10_wins(g.get("l10_a"))
        inj_h_cnt = int(g.get("inj_h_cnt") or 0)
        inj_a_cnt = int(g.get("inj_a_cnt") or 0)
        has_fatigue = bool(g.get("has_fatigue"))
        fat_list = g.get("fat_list") or []
        fat_str = g.get("fat_str") or "양 팀 정상 휴식"
        def _format_fat_spoken(fl):
            if not fl:
                return "양 팀 정상 휴식"
            by_team = {}
            for item in fl:
                parts = item.split()
                if len(parts) >= 2:
                    t_nm, tag = " ".join(parts[:-1]), parts[-1].replace("4일3경기", "4일 3경기")
                    by_team.setdefault(t_nm, []).append(tag)
                else:
                    by_team.setdefault("", []).append(item.replace("4일3경기", "4일 3경기"))
            segs = []
            for t_nm, tags in by_team.items():
                joined = "과 ".join(tags) if len(tags) == 2 and tags[0].endswith("백") else ", ".join(tags)
                segs.append(f"{t_nm} {joined}".strip())
            return ", ".join(segs)
        fat_spoken = _format_fat_spoken(fat_list)
        proj_h = _safe_float(g.get("proj_h"))
        proj_a = _safe_float(g.get("proj_a"))
        model_total = _safe_float(g.get("model_total"))
        total_line = _safe_float(g.get("total_line"))

        # 핵심 시그널 추출 (실제 일정 피로와 결장 변수를 명확히 분리!)
        if gap >= 5.0:
            signals.append((gap * 2.5, "MARKET_AI_GAP", f"시장({fav_shin:.0f}%) vs AI({fav_mod:.0f}%) {gap:.1f}%p 시각 차"))
        if 45.0 <= md_h <= 55.0 and l10_h is not None and l10_a is not None and abs(l10_h - l10_a) >= 2:
            l10_lead = ko_h if l10_h > l10_a else ko_a
            signals.append((14.0, "BOUNDARY_L10", f"박빙 경계 · 최근 10G {l10_lead} 우세 ({l10_h}승 vs {l10_a}승)"))
        if ou_pat in ("high", "low"):
            signals.append((11.0, "OU_PATTERN", f"AI {ou_lbl} ({mid_clean})"))
        if has_fatigue:
            signals.append((9.5, "FATIGUE", f"일정 변수: {fat_str}"))
        if (inj_h_cnt + inj_a_cnt) >= 5 or max(inj_h_cnt, inj_a_cnt) >= 4:
            signals.append((8.8, "INJURY_WAVE", f"결장 변수: 홈 {inj_h_cnt}명 · 원정 {inj_a_cnt}명"))
        if tier == "DOMINANT":
            signals.append((8.0, "DOMINANT", f"{ai_fav_name} AI 승률 {ai_fav_mod:.0f}% 압도적 우세"))
        elif tier == "CLEAR_EDGE":
            signals.append((7.2, "CLEAR_EDGE", f"{ai_fav_name} AI 승률 {ai_fav_mod:.0f}% 뚜렷한 우세"))
        elif tier == "TIGHT_CLASH":
            signals.append((7.0, "TIGHT_CLASH", f"홈 {md_h:.0f}% vs 원정 {md_a:.0f}% 팽팽한 박빙 접전"))
        else:
            signals.append((6.6, "SLIGHT_EDGE", f"{ai_fav_name} AI 승률 {ai_fav_mod:.0f}% 근소 우세"))

        signals.sort(key=lambda x: x[0], reverse=True)
        primary = signals[0][1]
        top_summary = signals[0][2]

        # ---- 1) Slide B 하단 1줄 핵심 배너 (core_takeaway: 실제 수치 기반) ----
        net_lead = ko_h if net_h >= net_a else ko_a
        net_lead_v = net_h if net_h >= net_a else net_a
        net_lead_rk = net_rk_h if net_h >= net_a else net_rk_a
        if primary == "MARKET_AI_GAP":
            dir_short = "더 높게" if fav_diff > 0 else "더 신중하게"
            core_takeaway = f"시장-AI {gap:.1f}%p 시각 차 · AI는 {fav_name} 승률을 {dir_short} 평가"
        elif primary == "BOUNDARY_L10":
            l10_lead = ko_h if (l10_h or 0) > (l10_a or 0) else ko_a
            core_takeaway = f"박빙 경계 핵심 · 최근 10G {ko_h} {l10_h}승 vs {ko_a} {l10_a}승 ({l10_lead} 우세)"
        elif primary == "OU_PATTERN":
            tot_txt = f"총점 {total_line:.1f}점" if total_line is not None else mid_clean.replace(f"· {ou_lbl}", "").strip()
            if abs(net_h - net_a) >= 5.0 and net_lead_rk:
                core_takeaway = f"AI {ou_lbl}({tot_txt}) · 순효율 {net_lead} {net_lead_rk}위 우위"
            else:
                core_takeaway = f"AI {ou_lbl} 포착({tot_txt}) · 슈팅 효율과 템포 점검"
        elif primary == "FATIGUE":
            rk_part = f" · 순효율 {net_lead} {net_lead_rk}위" if (abs(net_h - net_a) >= 4.0 and net_lead_rk) else ""
            core_takeaway = f"체력 변수({fat_str}){rk_part} · 4쿼터 집중력 핵심"
        elif primary == "INJURY_WAVE":
            core_takeaway = f"결장 변수(홈 {inj_h_cnt}명·원정 {inj_a_cnt}명) · 로테이션 공백 핵심"
        elif tier == "DOMINANT":
            rk_part = f"순효율 {net_lead_rk}위" if net_lead_rk else f"AI {ai_fav_mod:.0f}%"
            core_takeaway = f"{ai_fav_name} 압도적 우세({rk_part}) · 슈팅 효율 격차 주목"
        elif tier == "CLEAR_EDGE":
            core_takeaway = f"{ai_fav_name} 뚜렷한 우세(AI {ai_fav_mod:.0f}%) · 외곽 슈팅과 수비 상성 체크"
        elif tier == "TIGHT_CLASH":
            core_takeaway = f"팽팽한 박빙 승부(AI {md_h:.0f}%:{md_a:.0f}%) · 3점 효율과 클러치 핵심"
        else:
            core_takeaway = f"{ai_fav_name} 근소 우세 구도 · 공수 슈팅 밸런스 점검"

        # ---- 2) Slide A 대본 (오직 Slide A 화면 내용만 · 정확한 4단계 승률 표현 · 피로/결장 정확 구분) ----
        if tier == "DOMINANT":
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 {i_ga(ai_fav_name)} 압도적인 우세를 점한 일방적 구도입니다."
        elif tier == "CLEAR_EDGE":
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 {ai_fav_name} 쪽으로 무게추가 분명하게 기운 승부입니다."
        elif tier == "TIGHT_CLASH":
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 어느 한쪽으로 쉽게 기울지 않는 팽팽한 박빙 승부입니다."
        else:
            win_stmt = f"AI 모델 기준 홈 {md_h:.0f}퍼센트, 원정 {md_a:.0f}퍼센트로 {i_ga(ai_fav_name)} 근소한 우세를 잡은 구도입니다."

        # Slide A 보조 포인트 (하단 칩 / 총점 / 결장 중 가장 중요한 1개)
        extra_a = ""
        if has_fatigue:
            extra_a = f" 다만 하단 변수 칩에 {fat_spoken} 강행군이 걸려 있어 후반 체력 관리가 핵심 변수로 꼽힙니다."
        elif ou_lbl and total_line is not None:
            extra_a = f" 특히 총점 기준선 {total_line:.1f}점 구간에서 AI {ou_lbl}이 강하게 포착돼 점수대 흐름까지 함께 봐야 합니다."
        elif (inj_h_cnt + inj_a_cnt) >= 5 or max(inj_h_cnt, inj_a_cnt) >= 4:
            extra_a = f" 양 팀 모두 정상 휴식이지만 결장 인원이 홈 {inj_h_cnt}명, 원정 {inj_a_cnt}명으로 적지 않아 주축 로테이션 공백이 중요한 경기입니다."
        elif l10_h is not None and l10_a is not None and abs(l10_h - l10_a) >= 3:
            l10_lead = ko_h if l10_h > l10_a else ko_a
            extra_a = f" 최근 10경기 흐름에서는 {ko_h} {l10_h}승, {ko_a} {l10_a}승으로 {l10_lead} 쪽 기세가 뚜렷하게 앞섭니다."
        elif proj_h is not None and proj_a is not None and total_line is not None:
            extra_a = f" AI 예상 스코어는 {ko_h} {proj_h:.0f}점, {ko_a} {proj_a:.0f}점이며 총점 기준선은 {total_line:.1f}점으로 잡혀 있습니다."

        if primary == "MARKET_AI_GAP":
            dir_ko = "더 높게" if fav_diff > 0 else "한 단계 신중하게"
            gap_extra = ""
            if has_fatigue:
                gap_extra = f" 여기에 {fat_spoken} 일정 부담까지 겹쳐 있어 변수가 큽니다."
            elif ou_lbl and total_line is not None:
                gap_extra = f" 함께 표시된 총점 {total_line:.1f}점 구간에서는 AI {ou_lbl}도 포착됐습니다."
            sa = (
                f"{wa_gwa(ko_h)} {ko_a} 경기는 시장과 AI의 시각이 {gap:.1f}퍼센트포인트나 엇갈린 핵심 매치업입니다. "
                f"시장은 {fav_name} 승률을 {fav_shin:.0f}퍼센트로 보지만, AI 모델은 {fav_mod:.0f}퍼센트로 {dir_ko} 평가했습니다.{gap_extra}"
            )
        elif primary == "BOUNDARY_L10":
            l10_lead = ko_h if (l10_h or 0) > (l10_a or 0) else ko_a
            sa = (
                f"{wa_gwa(ko_h)} {ko_a} 경기는 {win_stmt} "
                f"이런 박빙 경계에서는 최근 10경기 흐름이 {ko_h} {l10_h}승, {ko_a} {l10_a}승으로 앞선 {l10_lead} 쪽 기세를 주목할 만합니다."
            )
        elif primary == "OU_PATTERN":
            tot_txt = f"예상 총점 기준선 {total_line:.1f}점에서 " if total_line is not None else ""
            fat_add = f" 여기에 {fat_spoken} 일정 변수까지 겹쳐 있습니다." if has_fatigue else ""
            sa = (
                f"{wa_gwa(ko_h)} {ko_a} 경기는 {win_stmt} "
                f"특히 {tot_txt}AI {ou_lbl} 시그널이 강하게 잡혀 득점 흐름이 돋보이는 매치업입니다.{fat_add}"
            )
        else:
            sa = f"{wa_gwa(ko_h)} {ko_a} 경기는 {win_stmt}{extra_a}"

        # ---- 3) Slide B 대본 (오직 Slide B 3대 카드 수치만 · 경기별 고유 공수 충돌 분석 · '대' 및 승률 % 반복 절대 금지!) ----
        # (b1) 카드 1(유효 야투율 eFG% · 허용) & 카드 2(3점 화력 3P% · 허용) 중 가장 결정적인 격차 1개 짚기
        def _rk(v):
            return f" 리그 {v}위" if v else ""

        efg_gap = abs((efg_h or 0) - (efg_a or 0)) if (efg_h is not None and efg_a is not None) else 0.0
        opp_efg_gap = abs((opp_efg_h or 0) - (opp_efg_a or 0)) if (opp_efg_h is not None and opp_efg_a is not None) else 0.0
        tp_rk_gap = abs((tp_rk_h or 15) - (tp_rk_a or 15)) if (tp_rk_h and tp_rk_a) else 0

        if tp_h and tp_a and tp_rk_h and opp_tp_rk_a and tp_rk_h <= 8 and opp_tp_rk_a >= 20:
            b1 = (
                f"세부 공수 지표를 보면 {ko_h}의 3점 성공률이 {tp_h:.1f}퍼센트로 리그 {tp_rk_h}위인 반면, "
                f"{ko_a}의 상대 3점 허용이 {opp_tp_a:.1f}퍼센트로 {opp_tp_rk_a}위에 머물러 외곽 화력 충돌이 가장 뚜렷합니다."
            )
        elif tp_h and tp_a and tp_rk_a and opp_tp_rk_h and tp_rk_a <= 8 and opp_tp_rk_h >= 20:
            b1 = (
                f"세부 공수 지표를 보면 원정 {ko_a}의 3점 성공률이 {tp_a:.1f}퍼센트로 리그 {tp_rk_a}위인데, "
                f"{ko_h}의 외곽 3점 허용이 {opp_tp_h:.1f}퍼센트로 {opp_tp_rk_h}위로 헐거워 외곽포에서 승부가 갈릴 구도입니다."
            )
        elif efg_h is not None and efg_a is not None and (efg_gap >= 2.2 or (efg_rk_h and efg_rk_a and abs(efg_rk_h - efg_rk_a) >= 12)):
            if efg_h >= efg_a:
                b_nm, b_v, b_r, w_nm, w_v, w_r = ko_h, efg_h, efg_rk_h, ko_a, efg_a, efg_rk_a
            else:
                b_nm, b_v, b_r, w_nm, w_v, w_r = ko_a, efg_a, efg_rk_a, ko_h, efg_h, efg_rk_h
            tp_note = ""
            if tp_h and tp_a and tp_rk_gap >= 10:
                tp_lead = ko_h if (tp_rk_h or 30) < (tp_rk_a or 30) else ko_a
                tp_lead_v = tp_h if tp_lead == ko_h else tp_a
                tp_lead_r = tp_rk_h if tp_lead == ko_h else tp_rk_a
                tp_note = f" 여기에 3점 성공률도 {i_ga(tp_lead)} {tp_lead_v:.1f}퍼센트로 리그 {tp_lead_r}위에 올라 공격 효율 격차가 큽니다."
            b1 = (
                f"세부 슈팅 효율을 보면 {ko_h} 유효 야투율 {efg_h:.1f}퍼센트{_rk(efg_rk_h)}, {ko_a} {efg_a:.1f}퍼센트{_rk(efg_rk_a)}로 "
                f"{i_ga(b_nm)} 야투 완성도에서 확실히 앞서 있습니다.{tp_note}"
            )
        elif tp_h is not None and tp_a is not None and tp_rk_gap >= 10:
            tp_lead = ko_h if (tp_rk_h or 30) < (tp_rk_a or 30) else ko_a
            b1 = (
                f"외곽 슈팅 지표를 보면 3점 성공률이 {ko_h} {tp_h:.1f}퍼센트{_rk(tp_rk_h)}, {ko_a} {tp_a:.1f}퍼센트{_rk(tp_rk_a)}로 "
                f"{i_ga(tp_lead)} 외곽 화력에서 뚜렷한 우위를 점하고 있습니다."
            )
        elif opp_efg_h is not None and opp_efg_a is not None and opp_efg_gap >= 1.8:
            def_lead = ko_h if opp_efg_h < opp_efg_a else ko_a
            b1 = (
                f"공수 슈팅 지표를 보면 공격 유효 야투율은 {ko_h} {efg_h:.1f}퍼센트, {ko_a} {efg_a:.1f}퍼센트로 비슷하지만, "
                f"상대 슈팅 허용에서 {ko_h} {opp_efg_h:.1f}퍼센트{_rk(opp_efg_rk_h)}, {ko_a} {opp_efg_a:.1f}퍼센트{_rk(opp_efg_rk_a)}로 {i_ga(def_lead)} 수비 억지력이 돋보입니다."
            )
        elif efg_h is not None and efg_a is not None and tp_h is not None and tp_a is not None:
            b1 = (
                f"세부 슈팅 지표를 보면 유효 야투율은 {ko_h} {efg_h:.1f}퍼센트{_rk(efg_rk_h)}, {ko_a} {efg_a:.1f}퍼센트{_rk(efg_rk_a)}이고, "
                f"3점 성공률은 {ko_h} {tp_h:.1f}퍼센트, {ko_a} {tp_a:.1f}퍼센트로 양 팀 화력이 팽팽하게 맞물려 있습니다."
            )
        else:
            b1 = f"세부 공수 매치업에서는 양 팀의 유효 야투율과 외곽 3점 수비 로테이션 완성도가 초반 흐름을 가릅니다."

        # (b2) 카드 3(순효율 마진 NetRtg · 30팀 순위 · 경기 속도 Pace · 총점 패턴)
        net_diff = abs(net_h - net_a)
        pace_diff = abs(pace_h - pace_a)
        tot_part = f"총점 기준선 {total_line:.1f}점" if total_line is not None else "예상 총점 구간"
        ro_a = "로" if net_rk_a else "으로"
        if net_diff >= 5.5:
            net_stmt = (
                f"팀 체급을 보여주는 순효율 마진에서도 {ko_h} {net_h:+.1f}점{_rk(net_rk_h)}, "
                f"{ko_a} {net_a:+.1f}점{_rk(net_rk_a)}{ro_a} {i_ga(net_lead)} 확실한 전력 우위를 기록 중입니다."
            )
        elif net_diff >= 2.0:
            net_stmt = (
                f"순효율 마진은 {ko_h} {net_h:+.1f}점{_rk(net_rk_h)}, {ko_a} {net_a:+.1f}점{_rk(net_rk_a)}{ro_a} "
                f"{i_ga(net_lead)} 공수 밸런스에서 한 발 앞서 있습니다."
            )
        else:
            net_stmt = (
                f"순효율 마진은 {ko_h} {net_h:+.1f}점{_rk(net_rk_h)}, {ko_a} {net_a:+.1f}점{_rk(net_rk_a)}{ro_a} "
                f"양 팀의 시즌 전체 전력 격차는 크지 않습니다."
            )

        if ou_pat == "low" and total_line is not None:
            mt_txt = f" AI 예상 총점이 {model_total:.1f}점으로" if model_total is not None else ""
            pace_stmt = f"{mt_txt} {tot_part} 아래의 저득점 패턴이 포착돼 수비 중심의 빡빡한 공방전이 예상됩니다."
        elif ou_pat == "high" and total_line is not None:
            mt_txt = f" AI 예상 총점이 {model_total:.1f}점으로" if model_total is not None else ""
            pace_stmt = f"{mt_txt} {tot_part}을 웃도는 다득점 패턴이 켜져 시원한 화력전 양상을 주목할 만합니다."
        elif pace_diff >= 2.5:
            fast_tm = ko_h if pace_h > pace_a else ko_a
            pace_stmt = f" 경기 속도는 {ko_h} {pace_h:.1f}, {ko_a} {pace_a:.1f}로 {i_ga(fast_tm)} 템포를 끌어올려 주도권을 쥐려는 구도입니다."
        else:
            pace_stmt = f" 경기 속도는 {ko_h} {pace_h:.1f}, {ko_a} {pace_a:.1f}이며 {tot_part}을 기준으로 공방이 펼쳐집니다."
        b2 = net_stmt + pace_stmt

        # (b3) 이 경기에서 시청자가 최종 판단해야 할 결정적 관전 결론 1문장 (중복/상투어 원천 차단)
        fav_is_fatigued = has_fatigue and any(ai_fav_name in f_item for f_item in fat_list)
        if primary == "MARKET_AI_GAP":
            b3 = (
                f"이처럼 시즌 순효율과 슈팅 지표, 최근 현장 변수가 엇갈리는 매치업인 만큼, "
                f"1쿼터 초반 외곽 슛 감각과 수비 리바운드 장악이 어느 쪽으로 기우는지가 오늘 경기 최대 승부처입니다."
            )
        elif has_fatigue and fav_is_fatigued:
            b3 = (
                f"객관적 지표는 {ai_fav_name} 쪽이 앞서지만 {fat_spoken} 일정 부담이 걸려 있어, "
                f"후반 4쿼터 수비 로테이션과 외곽 집중력이 무너지지 않는지가 이변 여부를 가를 핵심 포인트입니다."
            )
        elif has_fatigue:
            b3 = (
                f"여기에 {fat_spoken} 강행군 변수까지 겹쳐 있어, 후반으로 갈수록 체력이 떨어진 쪽의 "
                f"외곽 수비와 리바운드 집중력이 급격히 흔들릴 수 있다는 점을 꼭 염두에 두시기 바랍니다."
            )
        elif l10_h is not None and l10_a is not None and abs(l10_h - l10_a) >= 3:
            l10_lead = ko_h if l10_h > l10_a else ko_a
            b3 = (
                f"최근 10경기 성적도 {ko_h} {l10_h}승, {ko_a} {l10_a}승으로 {l10_lead} 쪽 상승세가 뚜렷한 만큼, "
                f"초반 기세 싸움에서 밀리지 않는 것이 오늘 경기의 가장 중요한 분수령입니다."
            )
        elif (inj_h_cnt + inj_a_cnt) >= 5 or max(inj_h_cnt, inj_a_cnt) >= 4:
            b3 = (
                f"일정 피로는 없지만 홈 {inj_h_cnt}명, 원정 {inj_a_cnt}명의 결장 변수가 큰 경기이므로, "
                f"경기 직전 확정 선발 라인업과 벤치 구간 득점 공백을 최우선으로 확인하시기 바랍니다."
            )
        elif ou_pat == "low":
            b3 = (
                f"공수 효율 대비 득점이 억제될 가능성이 큰 흐름인 만큼, 전반전 3점 성공률과 "
                f"하프코트 수비 완성도가 승패와 총점 흐름을 동시에 가를 핵심입니다."
            )
        elif ou_pat == "high":
            b3 = (
                f"양 팀 모두 공격 비중이 높아질 구도인 만큼, 빠른 트랜지션 득점과 외곽 3점 폭발력이 "
                f"어느 쪽에서 먼저 터지느냐가 오늘 경기의 결정적 관전 포인트입니다."
            )
        elif tier == "DOMINANT":
            b3 = (
                f"슈팅 효율과 순효율 모두 격차가 큰 만큼, 초반 1쿼터부터 {ai_fav_name} 쪽이 "
                f"정상 야투 리듬만 유지하면 일방적인 흐름으로 굳어질 가능성이 높습니다."
            )
        else:
            b3 = (
                f"결국 외곽 3점 수비 로테이션과 후반 클러치 구간 턴오버 관리에서 "
                f"먼저 안정을 찾는 팀이 오늘 경기의 주도권을 가져갈 전망입니다."
            )

        sb = f"{b1} {b2} {b3}"

    g["primary_angle"] = primary
    g["win_tier"] = tier
    g["core_signals"] = [s[2] for s in signals[:3]]
    g["core_takeaway"] = core_takeaway
    g["script_a"] = sa
    g["script_b"] = sb
    g["script"] = f"{sa} {sb}"
    return g


def enhance_scripts_with_gemini(games, sport, date_range_ko, window_label=""):
    """GEMINI_API_KEY가 있으면 6경기씩 청크 배치 호출로(21경기 대용량 타임아웃 방지)
    Slide A / Slide B 화면 내용과 100% 일치하는 풍성하고 비반복적인 한국어 해설 대본을 생성."""
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if not api_key or not games:
        print("[SCRIPT] GEMINI_API_KEY 미설정 -> 아키타입 기반 심층 폴백 대본 사용")
        return games

    sport_kr = "NBA" if sport == "nba" else "유럽 축구"
    banned = ("베팅", "배팅", "배당", "토토", "폴더", "프로토", "수익률", "85:15", "±")
    chunk_size = 6
    total_applied = 0

    for start in range(0, len(games), chunk_size):
        chunk = games[start:start + chunk_size]
        payload_games = []
        for offset, g in enumerate(chunk):
            gi = start + offset + 1
            item = {
                "idx": gi,
                "match": f"{g['ko_h']} vs {g['ko_a']}",
                "league": g.get("league", ""),
                "time_kst": g.get("time", ""),
                "slide_a_data": {
                    "elo_or_rec": f"{g.get('rec_h', '')} vs {g.get('rec_a', '')}",
                    "market_win_h": g.get("shin_h"),
                    "market_win_a": g.get("shin_a"),
                    "ai_win_h": g.get("mod_h"),
                    "ai_win_a": g.get("mod_a"),
                    "win_tier": g.get("win_tier"),
                    "fav": g.get("fav_name"),
                    "gap_pp": g.get("gap"),
                    "ou_pattern": g.get("ou_label") or "없음",
                    "mid_line": _clean_ui_text(g.get("mid_line", "")),
                    "risk_chips": [_clean_ui_text(c) for c in g.get("risk_chips", [])],
                    "primary_angle": g.get("primary_angle"),
                },
                "slide_b_data": {},
            }
            if sport == "soccer" and g.get("has_r5"):
                item["slide_b_data"] = {
                    "r5_sot_home": f"공격 {g.get('r5_sot_h', 0):.1f}, 허용 {g.get('r5_sota_h', 0):.1f}",
                    "r5_sot_away": f"공격 {g.get('r5_sot_a', 0):.1f}, 허용 {g.get('r5_sota_a', 0):.1f}",
                    "r5_xg_home": f"기대득점 {g.get('r5_xg_h', 0):.2f}, 기대실점 {g.get('r5_xga_h', 0):.2f}",
                    "r5_xg_away": f"기대득점 {g.get('r5_xg_a', 0):.2f}, 기대실점 {g.get('r5_xga_a', 0):.2f}",
                    "r5_pts_vs_xpts_home": f"실제 승점 {g.get('r5_pts_h', 0):.0f}, 기대승점 {g.get('r5_xpts_h', 0):.1f} (차이 {g.get('r5_diff_h', 0):+.1f})",
                    "r5_pts_vs_xpts_away": f"실제 승점 {g.get('r5_pts_a', 0):.0f}, 기대승점 {g.get('r5_xpts_a', 0):.1f} (차이 {g.get('r5_diff_a', 0):+.1f})",
                }
            elif sport == "nba":
                item["slide_b_data"] = {
                    "efg": f"홈 {g.get('efg_h')}% ({g.get('efg_rk_h')}위), 원정 {g.get('efg_a')}% ({g.get('efg_rk_a')}위)",
                    "opp_efg": f"홈 허용 {g.get('opp_efg_h')}% ({g.get('opp_efg_rk_h')}위), 원정 허용 {g.get('opp_efg_a')}% ({g.get('opp_efg_rk_a')}위)",
                    "tp_pct": f"홈 {g.get('tp_h')}% ({g.get('tp_rk_h')}위), 원정 {g.get('tp_a')}% ({g.get('tp_rk_a')}위)",
                    "opp_tp_pct": f"홈 허용 {g.get('opp_tp_h')}% ({g.get('opp_tp_rk_h')}위), 원정 허용 {g.get('opp_tp_a')}% ({g.get('opp_tp_rk_a')}위)",
                    "netrtg": f"홈 {float(g.get('net_h') or 0):+.1f} ({g.get('net_rk_h')}위), 원정 {float(g.get('net_a') or 0):+.1f} ({g.get('net_rk_a')}위)",
                    "pace": f"홈 {float(g.get('pace_h') or 99.5):.1f} ({g.get('pace_rk_h')}위), 원정 {float(g.get('pace_a') or 99.5):.1f} ({g.get('pace_rk_a')}위)",
                    "l10": f"홈 {g.get('l10_h') or '-'}, 원정 {g.get('l10_a') or '-'}",
                    "has_fatigue": bool(g.get("has_fatigue")),
                    "fatigue_detail": g.get("fat_str", "양 팀 정상 휴식"),
                    "injuries": f"홈 {g.get('inj_h_cnt', 0)}명, 원정 {g.get('inj_a_cnt', 0)}명",
                    "total_line": g.get("total_line"),
                    "model_total": g.get("model_total"),
                }
            payload_games.append(item)

        prompt = f"""당신은 무료 AI 스포츠 데이터 사이트 '경기판단 챌린지(ApexJudge)'의 유튜브 메인 해설가입니다.
영상은 각 경기마다 [화면 A]와 [화면 B] 두 장으로 나뉘어 재생됩니다. 시청자가 현재 보고 있는 화면과 나레이션이 100% 일치하도록, 각 경기의 핵심을 깊이 있고 생동감 있게 짚어주는 대본을 작성하세요.

[대상 일정] {date_range_ko} {window_label} {sport_kr} (전체 {len(games)}경기 중 {start + 1}~{start + len(chunk)}번 경기)

[화면-나레이션 100% 분리 및 발음 절대 규칙]
1. **숫자 사이 '대' 절대 사용 금지**: TTS 발음이 어색하므로 "1.05 대 1.86", "홈 59% 대 원정 19%"처럼 숫자 사이에 '대'를 절대 쓰지 마세요! 반드시 "홈 59퍼센트, 원정 19퍼센트", "기대득점 1.05, 기대실점 1.86"처럼 항목명과 쉼표로 자연스럽게 끊어 쓰세요.
2. **script_a (화면 A 전용 · 2~3문장 · 공백 포함 95~145자)**:
   - 오직 `slide_a_data`에 있는 정보만 말하세요: 매치업, 시장 승률 vs AI 승률 구도, 예상 득점 패턴, 하단 변수 칩. 엘로 레이팅은 가급적 언급하지 말고, 150점 이상 크게 벌어지고 다른 핵심 변수가 없을 때만 전력 차 근거로 짧게 언급하세요.
   - **절대 금지**: 아직 화면 B가 나오기 전이므로 최근 5경기 유효슈팅·기대득실·승점/기대승점을 절대 먼저 언급하지 마세요!
   - **승률 격차 표현 정확성**: `win_tier`가 `DOMINANT`면 "압도적 우세", `CLEAR_EDGE`면 "뚜렷한 우세", `TIGHT_CLASH`일 때만 "박빙", `SLIGHT_EDGE`일 때만 "근소 우세"로 정확히 표현하세요.
3. **script_b (화면 B 전용 · 3~4문장 · 공백 포함 165~235자)**:
   - 오직 `slide_b_data`에 있는 실제 숫자를 인용해 이 경기만의 핵심 승부처를 날카롭게 짚으세요:
     * (축구) 최근 5경기 유효슈팅 공수 비교, 기대득점·기대실점 비교, 실제 승점과 기대승점(거품/불운 여부)을 구체적 숫자와 함께 짚고 명쾌한 관전 결론으로 마무리하세요.
     * (NBA) 반드시 `유효 야투율(eFG%)`, `3점 성공률(3P%)·상대 허용`, `순효율 마진(NetRtg)`과 **30팀 리그 순위**, 그리고 `경기 속도·총점 패턴·최근 10경기 흐름` 중 이 경기에서 가장 극명한 격차나 상성 충돌을 구체적 숫자로 짚고, 무엇이 승부를 가를지 명확한 결론을 내세요. `has_fatigue`가 `false`인데 "일정 피로"를 언급하거나, 숫자를 빼고 두루뭉술하게 "상세 지표를 대조하세요" 같은 상투어는 절대 쓰지 마세요!
   - **절대 금지**: 화면 A에서 이미 보여주고 넘어온 시장 승률·AI 승률 퍼센트(%)를 화면 B에서 다시 반복하지 마세요!
4. **core_takeaway (화면 B 하단 1줄 배너 · 공백 포함 26~44자, 이모지 금지)**: 이 경기에서 시청자가 기억해야 할 가장 날카로운 한 줄 핵심.
5. **보안·클린 규칙**: 제공된 JSON 수치만 사용, 내부 수식 비율 금지, 베팅/배당/토토/폴더/픽/수익 등 사행성 단어 절대 금지.

[출력 형식]
반드시 아래 JSON 배열만 출력하세요 (마크다운 코드펜스 없이 순수 JSON):
[
  {{"idx": {start + 1}, "core_takeaway": "...", "script_a": "...", "script_b": "..."}},
  ...
]

[경기 데이터]
{json.dumps(payload_games, ensure_ascii=False)}"""

        try:
            url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key={api_key}"
            body = json.dumps({
                "contents": [{"parts": [{"text": prompt}]}],
                "generationConfig": {
                    "temperature": 0.6,
                    "responseMimeType": "application/json",
                }
            }).encode("utf-8")
            req = urllib.request.Request(url, data=body, headers={"Content-Type": "application/json"})
            with urllib.request.urlopen(req, timeout=50) as resp:
                res_data = json.loads(resp.read().decode("utf-8"))
            cand = (res_data.get("candidates") or [{}])[0]
            raw_txt = "".join(p.get("text", "") for p in (cand.get("content", {}).get("parts") or []))
            raw_txt = re.sub(r"^```(?:json)?\s*|\s*```$", "", raw_txt.strip())
            arr = json.loads(raw_txt)
            if isinstance(arr, list):
                by_idx = {int(x["idx"]): x for x in arr if isinstance(x, dict) and "idx" in x}
                for offset, g in enumerate(chunk):
                    gi = start + offset + 1
                    row = by_idx.get(gi)
                    if not row:
                        continue
                    sa = str(row.get("script_a") or "").strip()
                    sb = str(row.get("script_b") or "").strip()
                    ct = _clean_ui_text(str(row.get("core_takeaway") or "").strip())
                    bad_a = (sport == "soccer" and any(k in sa for k in ("기대승점", "최근 5경기", "유효슈팅"))) or (sport == "nba" and any(k in sa for k in ("유효 야투율", "3점 성공률", "순효율 마진")))
                    bad_b = any(k in sb for k in ("AI 승률", "시장 승률", "에이아이 승률"))
                    if len(sa) >= 40 and len(sb) >= 70 and not bad_a and not bad_b and not any(b in (sa + sb + ct) for b in banned):
                        g["script_a"] = sa
                        g["script_b"] = sb
                        g["script"] = f"{sa} {sb}"
                        if len(ct) >= 8:
                            g["core_takeaway"] = ct[:46]
                        total_applied += 1
        except Exception as e:
            print(f"[SCRIPT] Gemini 청크({start + 1}~{start + len(chunk)}) 폴백 (사유: {e})")

    print(f"[SCRIPT] Gemini 2.5 Flash 청크 심층 대본 적용 완료: {total_applied}/{len(games)}경기")
    return games


def generate_curiosity_titles(games, sport, date_label, window_mode="all"):
    """검색 키워드 우선 배치 + 호기심 훅 결합 유튜브 제목 & 썸네일 문구 생성 (사행성 단어 0%)"""
    top = max(games, key=lambda g: g.get("story_priority", 0))
    n = len(games)
    md = format_date_range_short(games, date_label)
    win_ko = format_window_label_ko(window_mode)
    win_suffix = f" ({win_ko})" if (sport == "soccer" and win_ko) else ""
    sport_kr = "NBA" if sport == "nba" else "유럽축구"
    top_match = f"{top['ko_h']} vs {top['ko_a']}"
    others = [g for g in games if g is not top]
    second_match = f" · {others[0]['ko_h']} vs {others[0]['ko_a']}" if others else ""

    if sport == "soccer":
        lg_tag = top.get("league") or "유럽축구"
        if lg_tag not in ("EPL", "라리가", "세리에A", "분데스리가", "리그1", "UCL"):
            lg_tag = "유럽축구"
        if top["story_type"] == "gap":
            thumb_hook = f"{top['fav_name']} {top['fav_shin']:.0f}%? AI는 {top['gap']:.0f}%p 낮춰 봤다!"
            title_main = f"[{md} {lg_tag}{win_suffix}] {top_match}{second_match} | AI 핵심 {n}경기 정리"
        elif top["story_type"] == "luck":
            thumb_hook = f"{top['r5_story_short']}! 최근 5G 내용 반전 체크"
            title_main = f"[{md} {lg_tag}{win_suffix}] {top_match}{second_match} | AI 핵심 포인트 {n}경기 정리"
        else:
            thumb_hook = f"{md} {sport_kr} {n}경기 · 최근 5G 거품·반등 체크"
            title_main = f"[{md} {lg_tag}{win_suffix}] {top_match}{second_match} | AI 핵심 포인트 {n}경기 정리"

        alt1 = f"[{md} 해외축구{win_suffix}] {top_match} 외 {max(n-1, 0)}경기 | AI 18대 지표 핵심 요약"
        alt2 = f"{md} {lg_tag} {top_match} 경기 분석 | 시장은 믿는데 AI는 다르게 본 {n}경기 핵심 데이터"
    else:
        if top["story_type"] == "gap":
            thumb_hook = f"{top['fav_name']} {top['fav_shin']:.0f}%? AI {top['gap']:.0f}%p 시각 차!"
            title_main = f"[{md} NBA] {top_match}{second_match} | AI가 {top['gap']:.1f}%p 다르게 본 {n}경기 분석"
        elif top["story_type"] == "fatigue":
            thumb_hook = f"{top['thumb_tag']} 변수! {md} NBA {n}경기 체크"
            title_main = f"[{md} NBA] {top_match}{second_match} | {top['thumb_tag']}·30팀 순위 {n}경기 분석"
        else:
            thumb_hook = f"{md} NBA {n}경기 · 3점 화력 vs 외곽수비 충돌"
            title_main = f"[{md} NBA] {top_match}{second_match} | 슈팅 공수·30팀 순위 핵심 {n}경기 분석"

        alt1 = f"[{md} NBA 분석] {top_match} 외 {max(n-1, 0)}경기 | 18대 지표·30팀 리그 순위 AI 리포트"
        alt2 = f"{md} NBA {top_match} 경기 분석 | 백투백·결장 변수 반영 핵심 {n}경기 데이터 정리"

    return thumb_hook, title_main, [alt1, alt2]


def _short_team(name):
    """썸네일 초대형 카피용 간결한 팀명"""
    mp = {
        "맨체스터 Utd": "맨유", "맨체스터 유나이티드": "맨유",
        "맨체스터 시티": "맨시티", "크리스탈 팰리스": "팰리스",
        "코번트리 시티": "코번트리", "토트넘 홋스퍼": "토트넘",
        "레알 마드리드": "레알", "바르셀로나": "바르샤",
        "아틀레티코 마드리드": "ATM", "바이에른 뮌헨": "바이에른",
        "보루시아 도르트문트": "도르트문트", "파리 생제르맹": "PSG",
        "골든스테이트": "GSW", "로스앤젤레스 레이커스": "레이커스",
        "LA 레이커스": "레이커스", "LA 클리퍼스": "클리퍼스",
    }
    return mp.get(name, name)


# ==================== v4.5 LIGHT EDITORIAL & 1.0s MOTION GRAPHIC ENGINE ====================
LT_BG         = (242, 247, 250)
LT_CARD       = (255, 255, 255)
LT_TINT       = (246, 248, 252)
LT_BORDER     = (218, 226, 238)
LT_INK        = (18, 26, 40)
LT_SUB        = (82, 95, 118)
LT_MUTED      = (128, 140, 160)
LT_ORANGE     = (234, 88, 12)
LT_ORANGE_BG  = (255, 237, 213)
LT_BLUE       = (29, 78, 216)
LT_BLUE_BG    = (239, 246, 255)
LT_GREEN      = (5, 150, 105)
LT_GREEN_DARK = (4, 120, 87)
LT_GREEN_BG   = (236, 253, 245)
LT_RED        = (220, 38, 38)
LT_RED_BG     = (254, 242, 242)
LT_CYAN       = (2, 132, 199)
LT_YELLOW     = (255, 230, 0)

_BASE_DIR = os.path.dirname(os.path.abspath(__file__))

def _asset_path(filename):
    for d in (_BASE_DIR, os.getcwd(), os.path.join(_BASE_DIR, "public")):
        p = os.path.join(d, filename)
        if os.path.exists(p):
            return p
    return None

def impact_fnt(size):
    return fnt(size, True)

def _ease_out(t):
    t = max(0.0, min(1.0, float(t)))
    return 1.0 - (1.0 - t) ** 3

def _tw(d, txt, font):
    bb = d.textbbox((0, 0), str(txt), font=font)
    return bb[2] - bb[0]

def _draw_shadow_card(im, box, r, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=22, offset=7):
    x0, y0, x1, y1 = [int(v) for v in box]
    sh = Image.new("RGBA", im.size, (0, 0, 0, 0))
    ImageDraw.Draw(sh).rounded_rectangle((x0 + 2, y0 + offset, x1 + 2, y1 + offset), radius=r, fill=(15, 23, 42, shadow_alpha))
    sh = sh.filter(ImageFilter.GaussianBlur(radius=10))
    im.alpha_composite(sh)
    ImageDraw.Draw(im).rounded_rectangle((x0, y0, x1, y1), radius=r, fill=fill, outline=outline, width=width)

def _select_thumb_games(games):
    if len(games) <= 5:
        return list(games)
    hero = max(games, key=lambda x: abs(x.get("gap", 0)))
    top5 = list(games[:5])
    if hero not in top5:
        top5[-1] = hero
    return top5

def render_thumbnail_v2(games, sport, date_label, thumb_hook, out_path, logo_dir):
    TW, TH = 1280, 720
    is_nba = (sport == "nba")

    if is_nba:
        bg_p = _asset_path("thumb_bg_nba.png")
        if bg_p:
            th = Image.open(bg_p).convert("RGBA").resize((TW, TH), Image.LANCZOS)
        else:
            th = make_gradient_bg(TW, TH, (20, 78, 196), (234, 162, 84)).convert("RGBA")
        scrim_col = (8, 16, 36)
        pill_bg, pill_fg, pill_out = (234, 88, 12, 245), (255, 255, 255), (255, 255, 255, 240)
        board_out = LT_ORANGE
        part1 = "NBA 전 경기 "
        part2 = "AI 데이터 분석"
    else:
        bg_p = _asset_path("icon-512.png")
        if bg_p:
            aj_src = Image.open(bg_p).convert("RGBA")
            scale = max(TW / aj_src.width, TH / aj_src.height)
            nw, nh = int(aj_src.width * scale), int(aj_src.height * scale)
            bg_aj = aj_src.resize((nw, nh), Image.LANCZOS)
            th = bg_aj.crop(((nw - TW) // 2, (nh - TH) // 2, (nw - TW) // 2 + TW, (nh - TH) // 2 + TH))
        else:
            th = make_gradient_bg(TW, TH, (16, 120, 60), (5, 150, 105)).convert("RGBA")
        scrim_col = (4, 38, 18)
        pill_bg, pill_fg, pill_out = (255, 255, 255, 245), LT_GREEN_DARK, LT_GREEN_DARK
        board_out = (255, 255, 255)
        part1 = "유럽 축구 "
        part2 = "AI 데이터 분석"

    scrim = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
    scd = ImageDraw.Draw(scrim)
    for y in range(215):
        a = int(175 * (1 - y / 215))
        scd.line((0, y, TW, y), fill=scrim_col + (a,))
    th.alpha_composite(scrim)

    if not is_nba and _asset_path("icon-512.png"):
        aj_badge = Image.open(_asset_path("icon-512.png")).convert("RGBA").resize((74, 74), Image.LANCZOS)
        mask_b = Image.new("L", (74, 74), 0)
        ImageDraw.Draw(mask_b).rounded_rectangle((0, 0, 74, 74), radius=16, fill=255)
        ImageDraw.Draw(th).rounded_rectangle((28, 20, 110, 102), radius=18, fill=(255, 255, 255, 235))
        th.paste(aj_badge, (32, 24), mask_b)

    td = ImageDraw.Draw(th)
    date_md = format_date_range_ko(games, date_label)
    pill_txt = f"{date_md} · AI 18대 지표 분석"
    pf = fnt(30, True)
    pw = _tw(td, pill_txt, pf) + 56
    td.rounded_rectangle((TW // 2 - pw // 2, 16, TW // 2 + pw // 2, 64), radius=24, fill=pill_bg, outline=pill_out, width=3)
    draw_text_center_v(td, TW // 2, 40, pill_txt, pf, pill_fg)

    imp = impact_fnt(74)
    w1 = _tw(td, part1, imp)
    w2 = _tw(td, part2, imp)
    sx = (TW - (w1 + w2)) // 2
    sy = 78 if is_nba else 82
    td.text((sx + 5, sy + 6), part1, font=imp, fill=(5, 10, 24), stroke_width=8, stroke_fill=(5, 10, 24))
    td.text((sx + w1 + 5, sy + 6), part2, font=imp, fill=(5, 10, 24), stroke_width=8, stroke_fill=(5, 10, 24))
    td.text((sx, sy), part1, font=imp, fill=LT_YELLOW, stroke_width=7, stroke_fill=(12, 20, 42))
    td.text((sx + w1, sy), part2, font=imp, fill=(255, 255, 255), stroke_width=7, stroke_fill=(12, 20, 42))

    extra_cnt = max(0, len(games) - 5)
    bx0, by0, bx1, by1 = 112, 182, TW - 112, TH - (58 if extra_cnt > 0 else 44)
    _draw_shadow_card(th, (bx0, by0, bx1, by1), 28, fill=(255, 255, 255, 250), outline=board_out, width=5, shadow_alpha=115, offset=12)
    td = ImageDraw.Draw(th)

    thumb_games = _select_thumb_games(games)
    hero = max(games, key=lambda x: abs(x.get("gap", 0))) if games else None
    n_rows = max(1, len(thumb_games))
    inner_top = by0 + 14
    inner_h = (by1 - by0) - 28
    row_h = inner_h // n_rows

    for i, g in enumerate(thumb_games):
        ry = inner_top + i * row_h
        rcy = ry + row_h // 2
        if i > 0:
            td.line((bx0 + 28, ry, bx1 - 28, ry), fill=(226, 232, 240), width=2)
        if g is hero:
            hl_bg = (255, 247, 237) if is_nba else LT_GREEN_BG
            hl_out = (251, 146, 60) if is_nba else (110, 231, 183)
            td.rounded_rectangle((bx0 + 14, ry + 4, bx1 - 14, ry + row_h - 4), radius=14, fill=hl_bg, outline=hl_out, width=2)

        glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"], en_name=g.get("en_h", ""))
        gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"], en_name=g.get("en_a", ""))
        l_sz = min(64, max(44, row_h - 22))
        paste_logo(th, glh, bx0 + 82, rcy, l_sz)
        paste_logo(th, gla, bx1 - 82, rcy, l_sz)
        td = ImageDraw.Draw(th)

        nf_h, _ = fit_font(td, g["ko_h"], 300, 42, 26, True)
        nf_a, _ = fit_font(td, g["ko_a"], 300, 42, 26, True)
        draw_text_center_v(td, bx0 + 295, rcy, g["ko_h"], nf_h, LT_INK)
        draw_text_center_v(td, bx1 - 295, rcy, g["ko_a"], nf_a, LT_INK)

        vs_bg = LT_ORANGE if g is hero else (LT_BLUE if is_nba else LT_GREEN_DARK)
        td.rounded_rectangle((TW // 2 - 42, rcy - 22, TW // 2 + 42, rcy + 22), radius=13, fill=vs_bg)
        draw_text_center_v(td, TW // 2, rcy, "VS", fnt(28, True), (255, 255, 255))

    if extra_cnt > 0:
        ftxt = f"+ 외 {extra_cnt}경기 포함 총 {len(games)}경기 핵심 분석 수록"
        ff = fnt(24, True)
        fw = _tw(td, ftxt, ff) + 48
        td.rounded_rectangle((TW // 2 - fw // 2, TH - 50, TW // 2 + fw // 2, TH - 10), radius=20, fill=(15, 23, 42, 235), outline=LT_YELLOW, width=2)
        draw_text_center_v(td, TW // 2, TH - 30, ftxt, ff, LT_YELLOW)

    th.convert("RGB").save(out_path, quality=95)


def render_dev_slide(games, sport, date_label, thumb_hook, out_path):
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG
    sport_kr = "NBA" if is_nba else "유럽 축구"

    im = Image.new("RGBA", (W, H), LT_BG + (255,))
    dd = ImageDraw.Draw(im)
    dd.rectangle((0, 0, W, 12), fill=accent)
    draw_rounded(dd, (670, 130, 1250, 200), 35, accent)
    draw_text_center_v(dd, W // 2, 165, "APEXJUDGE · 경기판단 챌린지", fnt(32, True), (255, 255, 255))
    date_rng = format_date_range_ko(games, date_label)
    draw_text_center(dd, W // 2, 254, f"{date_rng} {sport_kr} 핵심 AI 브리핑 ({len(games)}경기)" if not is_nba else f"{date_rng} {sport_kr} 전 경기({len(games)}경기) AI 브리핑", fnt(60, True), LT_INK)
    draw_text_center(dd, W // 2, 344, thumb_hook, fnt(40, True), LT_ORANGE if is_nba else LT_GREEN_DARK)

    _draw_shadow_card(im, (280, 444, 1640, 720), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=24, offset=8)
    dd = ImageDraw.Draw(im)
    draw_rounded(dd, (810, 480, 1110, 526), 23, accent_bg, outline=accent, width=2)
    draw_text_center_v(dd, W // 2, 503, "개발자 브리핑 안내", fnt(28, True), accent)
    draw_text_center(dd, W // 2, 566, "모든 경기 지표가 AI 데이터로 분석되는 만큼,", fnt(36, True), LT_INK)
    dev_sub = (
        "18대 핵심 지표와 30팀 순위, AI 다득점·저득점 패턴과 일정 변수를 알차게 정리해 드립니다."
        if is_nba else
        "최근 5경기 실전 흐름과 18대 핵심 지표, AI 득점 패턴과 6축 변수를 알차게 정리해 드립니다."
    )
    df, _ = fit_font(dd, dev_sub, 1280, 34, 24, False)
    draw_text_center(dd, W // 2, 628, dev_sub, df, LT_SUB)

    draw_rounded(dd, (500, 810, 1420, 886), 38, LT_CARD, outline=LT_BORDER, width=2)
    draw_text_center_v(dd, W // 2, 848, "100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터", fnt(27, True), LT_SUB)
    im.convert("RGB").save(out_path, quality=95)


def render_outro_slide(sport, out_path):
    """v4.5 Bright Light Editorial Outro Slide (기존 누락 복구)."""
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG

    im = _draw_light_bg(W, H, is_nba)
    dd = ImageDraw.Draw(im)
    dd.rectangle((0, 0, W, 12), fill=accent)

    draw_rounded(dd, (680, 146, 1240, 216), 35, accent)
    draw_text_center(dd, W // 2, 162, "APEXJUDGE · 경기판단 챌린지", fnt(32, True), (255, 255, 255))
    draw_text_center(dd, W // 2, 272, "전체 18대 AI 지표 · 실시간 결장 브리핑", fnt(58, True), LT_INK)
    draw_text_center(dd, W // 2, 358, "구독·좋아요 눌러주시면 매주 최신 데이터 브리핑을 받아보실 수 있습니다", fnt(32, True), LT_SUB)

    _draw_shadow_card(im, (340, 464, 1580, 770), 32, fill=LT_CARD, outline=accent, width=3, shadow_alpha=24, offset=10)
    dd = ImageDraw.Draw(im)
    draw_rounded(dd, (760, 504, 1160, 558), 27, accent_bg, outline=accent, width=2)
    draw_text_center(dd, W // 2, 514, "고정 댓글 링크 바로가기", fnt(28, True), accent)
    draw_text_center(dd, W // 2, 594, "https://apexjudge.com", fnt(54, True), LT_INK)
    sub_outro = (
        "NBA 18대 지표 · 30팀 순위 · AI 다득점/저득점 패턴 · 실시간 결장 100% 무료"
        if is_nba else
        "유럽축구 18대 지표 · 최근 5G 실전 지표 · 확정 선발 · 6축 변수 100% 무료"
    )
    draw_text_center(dd, W // 2, 686, sub_outro, fnt(29, True), LT_SUB)

    draw_rounded(dd, (500, 844, 1420, 916), 36, LT_CARD, outline=LT_BORDER, width=2)
    draw_text_center(dd, W // 2, 862, "100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터 플랫폼", fnt(26, True), LT_SUB)
    im.convert("RGB").save(out_path, quality=95)


def render_intro_overview_frame(games, sport, date_label, logo_dir, progress=1.0, illus_cache=None):
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG
    sport_kr = "NBA" if is_nba else "유럽 축구"

    im = Image.new("RGBA", (W, H), LT_BG + (255,))

    illus_im = illus_cache
    if illus_im is None:
        ip = _asset_path("intro_illus_nba.png" if is_nba else "intro_illus_soccer.png")
        if ip:
            illus_im = Image.open(ip).convert("RGBA").resize((800, 800), Image.LANCZOS)
    if illus_im is not None:
        ia = _ease_out(min(1.0, progress * 1.4))
        if ia > 0.02:
            if ia < 0.99:
                tmp = illus_im.copy()
                r, g_c, b, a = tmp.split()
                a = a.point(lambda p: int(p * ia))
                tmp.putalpha(a)
                im.alpha_composite(tmp, (W - 845, int(145 + (1 - ia) * 28)))
            else:
                im.alpha_composite(illus_im, (W - 845, 145))

    idw = ImageDraw.Draw(im)
    idw.rectangle((0, 0, W, 10), fill=accent)
    draw_rounded(idw, (90, 76, 405, 126), 25, accent_bg, outline=accent, width=2)
    draw_text_center_v(idw, 247, 101, "경기판단 챌린지 · AI 브리핑", fnt(24, True), accent)

    date_md = format_date_range_ko(games, date_label)
    idw.text((90, 154), f"{date_md} {sport_kr} 핵심 분석 ({len(games)}경기)" if not is_nba else f"{date_md} {sport_kr} 전 경기 ({len(games)}경기)", font=fnt(58, True), fill=LT_INK)
    sub_meta = f"{date_md} · 한국 시간 기준 · 18대 지표 핵심 요약" if is_nba else f"{date_md} · 한국 시간 기준 · 18대 지표 · 경기별 핵심 짚어주기"
    idw.text((94, 244), sub_meta, font=fnt(28, True), fill=LT_SUB)
    idw.line((90, 296, 1010, 296), fill=LT_BORDER, width=2)

    hero = max(games, key=lambda x: abs(x.get("gap", 0))) if games else None
    n = len(games)
    two_col = (n >= 7)

    for i, g in enumerate(games):
        start_t = (i / max(1, n)) * 0.65
        local_p = _ease_out((progress - start_t) / 0.35)
        if local_p <= 0.01:
            continue
        dx = int((1.0 - local_p) * -42)

        if not two_col:
            ly = 336 + i * (106 if n <= 5 else 92)
            rcy = ly + 38
            lx = 94 + dx
            idw.text((lx, ly + 18), g["time"], font=fnt(30, True), fill=LT_SUB)
            glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"], en_name=g.get("en_h", ""))
            gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"], en_name=g.get("en_a", ""))
            paste_logo(im, glh, lx + 146, rcy, 50)
            idw = ImageDraw.Draw(im)
            idw.text((lx + 184, ly + 16), g["ko_h"], font=fnt(33, True), fill=LT_INK)
            wh = _tw(idw, g["ko_h"], fnt(33, True))
            idw.text((lx + 184 + wh + 16, ly + 20), "vs", font=fnt(26, True), fill=LT_MUTED)
            xa = lx + 184 + wh + 72
            paste_logo(im, gla, xa, rcy, 50)
            idw = ImageDraw.Draw(im)
            idw.text((xa + 36, ly + 16), g["ko_a"], font=fnt(33, True), fill=LT_INK)
            if g is hero:
                wa = _tw(idw, g["ko_a"], fnt(33, True))
                bx = xa + 36 + wa + 16
                if bx + 110 < 1050:
                    draw_rounded(idw, (bx, ly + 16, bx + 108, ly + 54), 14, LT_ORANGE_BG, outline=LT_ORANGE, width=2)
                    draw_text_center(idw, bx + 54, ly + 22, "핵심 경기", fnt(20, True), LT_ORANGE)
        else:
            col = i // ((n + 1) // 2)
            row = i % ((n + 1) // 2)
            row_step = min(84, 620 // max(1, (n + 1) // 2))
            lx = (90 if col == 0 else 560) + dx
            ly = 322 + row * row_step
            rcy = ly + 30
            idw.text((lx, ly + 14), g["time"], font=fnt(22, True), fill=LT_SUB)
            glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"], en_name=g.get("en_h", ""))
            gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"], en_name=g.get("en_a", ""))
            paste_logo(im, glh, lx + 92, rcy, 36)
            idw = ImageDraw.Draw(im)
            txt = f"{_short_team(g['ko_h'])} vs {_short_team(g['ko_a'])}"
            tf_c, _ = fit_font(idw, txt, 290, 24, 18, True)
            idw.text((lx + 118, ly + 14), txt, font=tf_c, fill=LT_INK)
            wt = _tw(idw, txt, tf_c)
            paste_logo(im, gla, lx + 118 + wt + 24, rcy, 36)
            idw = ImageDraw.Draw(im)

    idw.text((94, H - 80), "100% 무료 순수 스포츠 데이터 분석  ·  apexjudge.com", font=fnt(26, True), fill=LT_MUTED)
    return im.convert("RGB")


def _draw_light_bg(W, H, is_nba):
    c_top = (232, 241, 252) if is_nba else (230, 245, 241)
    c_bot = (248, 250, 252)
    return make_gradient_bg(W, H, c_top, c_bot).convert("RGBA")

def _draw_top_broadcast_bar(im, idx, total, g, accent):
    W = im.width
    d = ImageDraw.Draw(im)
    d.rectangle((0, 0, W, 96), fill=(255, 255, 255, 245))
    d.line((0, 96, W, 96), fill=(226, 232, 240), width=2)
    seg_w = W / max(1, total)
    d.rectangle((0, 0, int(seg_w * idx), 6), fill=accent)
    draw_rounded(d, (64, 24, 224, 72), 24, accent)
    draw_text_center(d, 144, 32, f"MATCH {idx}/{total}", fnt(25, True), (255, 255, 255))
    d.text((246, 31), f"{g['date_full'][5:]} {g['time']}   |   {g['league']} AI 데이터 브리핑", font=fnt(28, True), fill=LT_INK)
    draw_rounded(d, (W - 390, 26, W - 64, 70), 22, (241, 245, 249), outline=(226, 232, 240), width=1)
    draw_text_center(d, W - 227, 34, "APEXJUDGE · 경기판단 챌린지", fnt(22, True), LT_SUB)

def _extract_mini_stats(g, side):
    cards = g.get("hero_cards") or []
    key = "h_val" if side == "h" else "a_val"
    out = []
    for c in cards[:2]:
        ttl = _clean_ui_text(c.get("title", "")).split("(")[0].strip()
        if len(ttl) > 10:
            ttl = ttl[:10]
        val = _clean_ui_text(c.get(key, "-"))
        if "/" in val:
            val = val.split("/")[0].strip()
        out.append((ttl, val))
    return out

def render_slide_a_frame(g, idx, total, logo_dir, progress=1.0):
    W, H = 1920, 1080
    is_nba = (g["sport"] == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    im = _draw_light_bg(W, H, is_nba)
    _draw_top_broadcast_bar(im, idx, total, g, accent)
    sd = ImageDraw.Draw(im)

    p_cards = _ease_out(min(1.0, progress / 0.55))
    off_l = int((1.0 - p_cards) * -120)
    off_r = int((1.0 - p_cards) * 120)

    card_y0, card_y1 = 128, 622
    left_box  = (88 + off_l, card_y0, W // 2 - 44 + off_l, card_y1)
    right_box = (W // 2 + 44 + off_r, card_y0, W - 88 + off_r, card_y1)

    _draw_shadow_card(im, left_box, 30, fill=(255, 255, 255, 252), outline=(214, 232, 226), width=2, shadow_alpha=20, offset=10)
    _draw_shadow_card(im, right_box, 30, fill=(255, 255, 255, 252), outline=(214, 226, 244), width=2, shadow_alpha=20, offset=10)
    sd = ImageDraw.Draw(im)

    draw_rounded(sd, (left_box[0] + 12, card_y0 + 12, left_box[2] - 12, card_y0 + 64), 18, LT_GREEN_BG)
    draw_rounded(sd, (right_box[0] + 12, card_y0 + 12, right_box[2] - 12, card_y0 + 64), 18, LT_BLUE_BG)

    lcx = (left_box[0] + left_box[2]) // 2
    rcx = (right_box[0] + right_box[2]) // 2
    draw_text_center(sd, lcx, card_y0 + 23, "HOME  ·  홈 팀", fnt(24, True), LT_GREEN_DARK)
    draw_text_center(sd, rcx, card_y0 + 23, "AWAY  ·  원정 팀", fnt(24, True), LT_BLUE)

    lcy_logo = card_y0 + 168
    sd.ellipse((lcx - 94, lcy_logo - 94, lcx + 94, lcy_logo + 94), fill=(244, 250, 247), outline=(187, 235, 215), width=3)
    sd.ellipse((rcx - 94, lcy_logo - 94, rcx + 94, lcy_logo + 94), fill=(242, 247, 254), outline=(191, 219, 254), width=3)

    lh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"], fallback_bg=LT_GREEN, en_name=g.get("en_h", ""))
    la = get_logo(g.get("logo_a"), logo_dir, g["ko_a"], fallback_bg=LT_BLUE, en_name=g.get("en_a", ""))
    paste_logo(im, lh, lcx, lcy_logo, 148)
    paste_logo(im, la, rcx, lcy_logo, 148)
    sd = ImageDraw.Draw(im)

    nf_h, _ = fit_font(sd, g["ko_h"], 700, 56, 34, True)
    nf_a, _ = fit_font(sd, g["ko_a"], 700, 56, 34, True)
    draw_text_center(sd, lcx, card_y0 + 276, g["ko_h"], nf_h, LT_INK)
    draw_text_center(sd, rcx, card_y0 + 276, g["ko_a"], nf_a, LT_INK)

    rec_h = _clean_ui_text(g.get("rec_h", ""))
    rec_a = _clean_ui_text(g.get("rec_a", ""))
    if rec_h:
        rw = _tw(sd, rec_h, fnt(24, True)) + 36
        draw_rounded(sd, (lcx - rw // 2, card_y0 + 346, lcx + rw // 2, card_y0 + 386), 20, (241, 245, 249))
        draw_text_center(sd, lcx, card_y0 + 353, rec_h, fnt(24, True), LT_SUB)
    if rec_a:
        rw = _tw(sd, rec_a, fnt(24, True)) + 36
        draw_rounded(sd, (rcx - rw // 2, card_y0 + 346, rcx + rw // 2, card_y0 + 386), 20, (241, 245, 249))
        draw_text_center(sd, rcx, card_y0 + 353, rec_a, fnt(24, True), LT_SUB)

    for box_c, side_k, s_bg, s_fg in ((left_box, "h", (245, 251, 248), LT_GREEN_DARK), (right_box, "a", (244, 248, 255), LT_BLUE)):
        stats = _extract_mini_stats(g, side_k)
        if stats:
            sy0, sy1 = card_y1 - 88, card_y1 - 18
            mw = (box_c[2] - box_c[0] - 48) // 2
            for si, (st_lbl, st_val) in enumerate(stats[:2]):
                sx0 = box_c[0] + 18 + si * (mw + 12)
                sx1 = sx0 + mw
                draw_rounded(sd, (sx0, sy0, sx1, sy1), 16, s_bg, outline=(226, 232, 240), width=1)
                draw_text_center(sd, (sx0 + sx1) // 2, sy0 + 8, st_lbl, fnt(19, True), LT_MUTED)
                vf, _ = fit_font(sd, st_val, mw - 20, 24, 18, True)
                draw_text_center(sd, (sx0 + sx1) // 2, sy0 + 35, st_val, vf, s_fg)

    p_vs = _ease_out(max(0.0, (progress - 0.16) / 0.36))
    if p_vs > 0.05:
        vr = max(14, int(52 * p_vs))
        vcy = (card_y0 + card_y1) // 2 - 10
        sd.ellipse((W // 2 - vr - 8, vcy - vr - 8, W // 2 + vr + 8, vcy + vr + 8), fill=(255, 255, 255, 240))
        sd.ellipse((W // 2 - vr, vcy - vr, W // 2 + vr, vcy + vr), fill=LT_ORANGE)
        if p_vs > 0.55:
            draw_text_center_v(sd, W // 2, vcy, "VS", fnt(40, True), (255, 255, 255))

    p_bars = _ease_out(max(0.0, (progress - 0.22) / 0.78))
    _draw_shadow_card(im, (88, 652, W - 88, 1024), 30, fill=(255, 255, 255, 252), outline=(220, 228, 238), width=2, shadow_alpha=20, offset=10)
    sd = ImageDraw.Draw(im)

    is_big_gap = abs(g.get("gap", 0)) >= 10
    badge_bg = LT_RED_BG if is_big_gap else LT_ORANGE_BG
    badge_fg = LT_RED if is_big_gap else LT_ORANGE
    draw_rounded(sd, (128, 682, 430, 734), 26, badge_bg, outline=badge_fg, width=2)
    draw_text_center_v(sd, 279, 708, f"시장-AI {abs(g.get('gap', 0)):.1f}%p 시각 차", fnt(25, True), badge_fg)

    summary_txt = f"시장은 {g['fav_name']} {g['fav_shin']:.0f}% 우세, AI 모델은 {g['fav_mod']:.0f}%로 평가"
    sf, _ = fit_font(sd, summary_txt, W - 580, 31, 22, True)
    sd.text((454, 690), summary_txt, font=sf, fill=LT_INK)

    bar_x0, bar_x1 = 356, W - 136
    bar_w = bar_x1 - bar_x0

    def _draw_prob_row(y, label, h_pct, a_pct, h_col, a_col, d_pct=None):
        cy_bar = y + 29
        draw_text_left_v(sd, 132, cy_bar, label, fnt(27, True), LT_SUB)
        cur_w = int(bar_w * p_bars)
        draw_rounded(sd, (bar_x0, y, bar_x1, y + 58), 16, (232, 238, 246))
        if cur_w > 24:
            if d_pct is None:
                hw = int(cur_w * (h_pct / 100.0))
                aw = cur_w - hw
                draw_rounded(sd, (bar_x0, y, bar_x0 + cur_w, y + 58), 16, a_col)
                if hw > 24:
                    draw_rounded(sd, (bar_x0, y, bar_x0 + hw, y + 58), 16, h_col)
                    sd.line((bar_x0 + hw, y, bar_x0 + hw, y + 58), fill=(255, 255, 255), width=4)
                f_b = fnt(26, True)
                h_txt = f"{_short_team(g['ko_h'])} {h_pct*p_bars:.0f}%"
                a_txt = f"{_short_team(g['ko_a'])} {a_pct*p_bars:.0f}%"
                if hw >= _tw(sd, h_txt, f_b) + 28:
                    draw_text_left_v(sd, bar_x0 + 20, cy_bar, h_txt, f_b, (255, 255, 255))
                elif hw >= 70:
                    draw_text_left_v(sd, bar_x0 + 14, cy_bar, f"{h_pct*p_bars:.0f}%", fnt(22, True), (255, 255, 255))
                if cur_w > 340:
                    if aw >= _tw(sd, a_txt, f_b) + 28:
                        draw_text_right_v(sd, bar_x0 + cur_w - 20, cy_bar, a_txt, f_b, (255, 255, 255))
                    elif aw >= 70:
                        draw_text_right_v(sd, bar_x0 + cur_w - 14, cy_bar, f"{a_pct*p_bars:.0f}%", fnt(22, True), (255, 255, 255))
            else:
                hw = int(cur_w * (h_pct / 100.0))
                dw = int(cur_w * (d_pct / 100.0))
                aw = cur_w - hw - dw
                draw_rounded(sd, (bar_x0, y, bar_x0 + cur_w, y + 58), 16, a_col)
                if hw + dw > 24:
                    draw_rounded(sd, (bar_x0, y, bar_x0 + hw + dw, y + 58), 16, (148, 163, 184))
                if hw > 24:
                    draw_rounded(sd, (bar_x0, y, bar_x0 + hw, y + 58), 16, h_col)
                f_h = fnt(25, True)
                f_d = fnt(23, True)
                h_txt = f"홈 {h_pct*p_bars:.0f}%"
                d_txt = f"무 {d_pct*p_bars:.0f}%"
                a_txt = f"원정 {a_pct*p_bars:.0f}%"
                if hw >= _tw(sd, h_txt, f_h) + 24:
                    draw_text_left_v(sd, bar_x0 + 18, cy_bar, h_txt, f_h, (255, 255, 255))
                elif hw >= 56:
                    draw_text_center_v(sd, bar_x0 + hw // 2, cy_bar, f"{h_pct*p_bars:.0f}%", fnt(20, True), (255, 255, 255))
                if cur_w > 460:
                    if dw >= _tw(sd, d_txt, f_d) + 14:
                        draw_text_center_v(sd, bar_x0 + hw + dw // 2, cy_bar, d_txt, f_d, (255, 255, 255))
                    elif dw >= 52:
                        draw_text_center_v(sd, bar_x0 + hw + dw // 2, cy_bar, f"{d_pct*p_bars:.0f}%", fnt(20, True), (255, 255, 255))
                    if aw >= _tw(sd, a_txt, f_h) + 24:
                        draw_text_right_v(sd, bar_x0 + cur_w - 18, cy_bar, a_txt, f_h, (255, 255, 255))
                    elif aw >= 56:
                        draw_text_center_v(sd, bar_x0 + hw + dw + aw // 2, cy_bar, f"{a_pct*p_bars:.0f}%", fnt(20, True), (255, 255, 255))

    _draw_prob_row(764, "시장 기대 승률", g["shin_h"], g["shin_a"], LT_GREEN, LT_BLUE, g.get("shin_d"))
    _draw_prob_row(846, "AI 모델 승률", g["mod_h"], g["mod_a"], (13, 148, 136), (59, 130, 246), g.get("mod_d"))

    draw_rounded(sd, (128, 934, W - 128, 994), 18, (248, 250, 252), outline=(226, 232, 240), width=1)
    sd.ellipse((150, 954, 168, 972), fill=LT_ORANGE)
    sd.text((180, 947), "핵심 변수", font=fnt(23, True), fill=LT_ORANGE)
    clean_chips = [_clean_ui_text(c) for c in g.get("risk_chips", [])[:3] if _clean_ui_text(c)]
    risk_line = "   |   ".join(clean_chips) if clean_chips else "특이 변수 없음"
    rf, _ = fit_font(sd, risk_line, W - 460, 24, 18, True)
    sd.text((296, 947), risk_line, font=rf, fill=LT_INK)
    return im.convert("RGB")


def render_slide_b_frame(g, idx, total, logo_dir, progress=1.0):
    W, H = 1920, 1080
    is_nba = (g["sport"] == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    im = _draw_light_bg(W, H, is_nba)
    _draw_top_broadcast_bar(im, idx, total, g, accent)
    sd = ImageDraw.Draw(im)

    sd.text((88, 122), "핵심 3대 지표 정밀 비교", font=fnt(44, True), fill=LT_INK)
    sub_r = "18대 지표 슈팅 공수 · 30팀 리그 순위" if is_nba else "최근 5경기 실전 경기력 · 유효슈팅 · 기대득실 · 승점"
    draw_text_right(sd, W - 88, 134, sub_r, fnt(25, True), LT_SUB)

    cards = g.get("hero_cards", [])[:3]
    cy = 196
    card_h = 212
    for ci, c in enumerate(cards):
        st = ci * 0.16
        pc = _ease_out(max(0.0, (progress - st) / 0.56))
        if pc <= 0.02:
            cy += card_h + 22
            continue
        dy = int((1.0 - pc) * 44)
        y0, y1 = cy + dy, cy + card_h + dy
        _draw_shadow_card(im, (88, y0, W - 88, y1), 26, fill=(255, 255, 255, 252), outline=(220, 228, 238), width=2, shadow_alpha=18, offset=8)
        sd = ImageDraw.Draw(im)

        draw_rounded(sd, (88, y0 + 22, 98, y1 - 22), 5, accent)

        c_title = _clean_ui_text(c.get("title", ""))
        sd.text((126, y0 + 20), c_title, font=fnt(31, True), fill=LT_INK)
        b_txt = _clean_ui_text(c.get("badge", ""))
        if b_txt:
            bf = fnt(24, True)
            bw = _tw(sd, b_txt, bf) + 40
            is_warn = any(k in b_txt for k in ("거품", "과열", "주의", "경고", "열세", "다득점"))
            b_bg = LT_ORANGE_BG if is_warn else (LT_BLUE_BG if (is_nba or "저득점" in b_txt) else LT_GREEN_BG)
            b_fg = LT_ORANGE if is_warn else (LT_BLUE if "저득점" in b_txt else accent)
            draw_rounded(sd, (W - 122 - bw, y0 + 18, W - 122, y0 + 62), 22, b_bg, outline=b_fg, width=2)
            draw_text_center_v(sd, W - 122 - bw // 2, y0 + 40, b_txt, bf, b_fg)

        box_y0, box_y1 = y0 + 78, y1 - 20
        mid_x = W // 2
        h_box = (126, box_y0, mid_x - 36, box_y1)
        a_box = (mid_x + 36, box_y0, W - 122, box_y1)

        draw_rounded(sd, h_box, 18, (243, 250, 247), outline=(196, 232, 218), width=2)
        draw_rounded(sd, a_box, 18, (243, 247, 255), outline=(196, 218, 248), width=2)
        draw_text_center(sd, mid_x, (box_y0 + box_y1) // 2 - 14, "VS", fnt(22, True), LT_MUTED)

        sd.text((h_box[0] + 24, box_y0 + 14), f"HOME · {g['ko_h']}", font=fnt(22, True), fill=LT_GREEN_DARK)
        h_val = _clean_ui_text(c.get("h_val", "-"))
        hf, _ = fit_font(sd, h_val, (h_box[2] - h_box[0]) - 48, 37, 24, True)
        sd.text((h_box[0] + 24, box_y0 + 50), h_val, font=hf, fill=LT_INK)

        sd.text((a_box[0] + 24, box_y0 + 14), f"AWAY · {g['ko_a']}", font=fnt(22, True), fill=LT_BLUE)
        a_val = _clean_ui_text(c.get("a_val", "-"))
        af, _ = fit_font(sd, a_val, (a_box[2] - a_box[0]) - 48, 37, 24, True)
        sd.text((a_box[0] + 24, box_y0 + 50), a_val, font=af, fill=LT_INK)

        cy += card_h + 22

    p_bot = _ease_out(max(0.0, (progress - 0.48) / 0.52))
    if p_bot > 0.05:
        by_off = int((1.0 - p_bot) * 36)
        _draw_shadow_card(im, (88, 916 + by_off, W - 88, 1020 + by_off), 24, fill=(255, 250, 240, 252), outline=(251, 191, 36), width=2, shadow_alpha=14, offset=6)
        sd = ImageDraw.Draw(im)
        draw_rounded(sd, (116, 940 + by_off, 304, 996 + by_off), 28, LT_ORANGE)
        draw_text_center_v(sd, 210, 968 + by_off, "핵심 포인트", fnt(25, True), (255, 255, 255))
        rtxt = _clean_ui_text(g.get("core_takeaway") or "")
        if not rtxt:
            chips = [_clean_ui_text(x) for x in g.get("risk_chips", [])[:3] if _clean_ui_text(x)]
            rtxt = "   |   ".join(chips)
        rf, _ = fit_font(sd, rtxt, W - 456, 29, 21, True)
        draw_text_left_v(sd, 326, 968 + by_off, rtxt, rf, LT_INK)

    return im.convert("RGB")


def render_shorts_graphics(games, sport, date_label, thumb_hook, short_dir, logo_dir):
    SW, SH = 1080, 1920
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG
    sport_kr = "NBA" if is_nba else "유럽 축구"
    hero = max(games, key=lambda x: abs(x.get("gap", 0)))

    s1 = _draw_light_bg(SW, SH, is_nba)
    d1 = ImageDraw.Draw(s1)
    draw_rounded(d1, (SW // 2 - 230, 76, SW // 2 + 230, 140), 32, accent)
    draw_text_center(d1, SW // 2, 91, f"{date_label[5:]} {sport_kr} AI 핵심 브리핑", fnt(31, True), (255, 255, 255))

    sh_hook = f"{hero['ko_h']} vs {hero['ko_a']} · AI {abs(hero['gap']):.1f}%p 시각 차 체크!" if abs(hero.get("gap", 0)) >= 4.0 else f"{hero['ko_h']} vs {hero['ko_a']} · 핵심 데이터 비교!"
    hf, _ = fit_font(d1, sh_hook, SW - 100, 46, 28, True)
    draw_text_center(d1, SW // 2, 178, sh_hook, hf, LT_INK)

    _draw_shadow_card(s1, (56, 276, SW // 2 - 22, 816), 30, fill=(255, 255, 255, 252), outline=(196, 232, 218), width=2, shadow_alpha=20, offset=10)
    _draw_shadow_card(s1, (SW // 2 + 22, 276, SW - 56, 816), 30, fill=(255, 255, 255, 252), outline=(196, 218, 248), width=2, shadow_alpha=20, offset=10)
    d1 = ImageDraw.Draw(s1)
    draw_rounded(d1, (68, 288, SW // 2 - 34, 340), 18, LT_GREEN_BG)
    draw_rounded(d1, (SW // 2 + 34, 288, SW - 68, 340), 18, LT_BLUE_BG)

    lcx = (56 + SW // 2 - 22) // 2
    rcx = (SW // 2 + 22 + SW - 56) // 2
    draw_text_center(d1, lcx, 299, "HOME", fnt(25, True), LT_GREEN_DARK)
    draw_text_center(d1, rcx, 299, "AWAY", fnt(25, True), LT_BLUE)

    d1.ellipse((lcx - 86, 446 - 86, lcx + 86, 446 + 86), fill=(244, 250, 247), outline=(187, 235, 215), width=3)
    d1.ellipse((rcx - 86, 446 - 86, rcx + 86, 446 + 86), fill=(242, 247, 254), outline=(191, 219, 254), width=3)
    lh = get_logo(hero.get("logo_h"), logo_dir, hero["ko_h"], fallback_bg=LT_GREEN, en_name=hero.get("en_h", ""))
    la = get_logo(hero.get("logo_a"), logo_dir, hero["ko_a"], fallback_bg=LT_BLUE, en_name=hero.get("en_a", ""))
    paste_logo(s1, lh, lcx, 446, 136)
    paste_logo(s1, la, rcx, 446, 136)
    d1 = ImageDraw.Draw(s1)

    nf1, _ = fit_font(d1, hero["ko_h"], 410, 44, 28, True)
    nf2, _ = fit_font(d1, hero["ko_a"], 410, 44, 28, True)
    draw_text_center(d1, lcx, 558, hero["ko_h"], nf1, LT_INK)
    draw_text_center(d1, rcx, 558, hero["ko_a"], nf2, LT_INK)

    rh = _clean_ui_text(hero.get("rec_h", ""))
    ra = _clean_ui_text(hero.get("rec_a", ""))
    draw_text_center(d1, lcx, 626, rh, fnt(26, True), LT_SUB)
    draw_text_center(d1, rcx, 626, ra, fnt(26, True), LT_SUB)

    for cx_s, bx0, bx1, side_k, s_bg, s_fg in ((lcx, 76, SW // 2 - 42, "h", (245, 251, 248), LT_GREEN_DARK), (rcx, SW // 2 + 42, SW - 76, "a", (244, 248, 255), LT_BLUE)):
        st = _extract_mini_stats(hero, side_k)
        if st:
            draw_rounded(d1, (bx0, 682, bx1, 790), 18, s_bg, outline=(226, 232, 240), width=1)
            draw_text_center(d1, cx_s, 698, st[0][0], fnt(21, True), LT_MUTED)
            vf, _ = fit_font(d1, st[0][1], (bx1 - bx0) - 24, 30, 21, True)
            draw_text_center(d1, cx_s, 734, st[0][1], vf, s_fg)

    d1.ellipse((SW // 2 - 46, 514 - 46, SW // 2 + 46, 514 + 46), fill=(255, 255, 255, 245))
    d1.ellipse((SW // 2 - 38, 514 - 38, SW // 2 + 38, 514 + 38), fill=LT_ORANGE)
    draw_text_center(d1, SW // 2, 496, "VS", fnt(32, True), (255, 255, 255))

    _draw_shadow_card(s1, (56, 864, SW - 56, 1344), 32, fill=(255, 255, 255, 252), outline=LT_ORANGE, width=3, shadow_alpha=20, offset=10)
    d1 = ImageDraw.Draw(s1)
    draw_rounded(d1, (SW // 2 - 210, 898, SW // 2 + 210, 956), 29, LT_ORANGE_BG, outline=LT_ORANGE, width=2)
    draw_text_center(d1, SW // 2, 910, f"시장-AI {abs(hero['gap']):.1f}%p 시각 차", fnt(30, True), LT_ORANGE)

    draw_rounded(d1, (96, 990, 466, 1216), 24, (242, 247, 255), outline=(196, 218, 248), width=2)
    draw_rounded(d1, (614, 990, SW - 96, 1216), 24, (242, 251, 247), outline=(187, 235, 215), width=2)
    draw_text_center(d1, 281, 1012, "시장 기대 승률", fnt(27, True), LT_SUB)
    draw_text_center(d1, 281, 1062, f"{hero['fav_shin']:.0f}%", fnt(84, True), LT_BLUE)
    draw_text_center(d1, 281, 1164, hero["fav_name"], fnt(25, True), LT_INK)

    draw_text_center(d1, SW // 2, 1076, "→", fnt(62, True), LT_ORANGE)

    draw_text_center(d1, 799, 1012, "AI 모델 승률", fnt(27, True), LT_SUB)
    draw_text_center(d1, 799, 1062, f"{hero['fav_mod']:.0f}%", fnt(84, True), LT_GREEN)
    draw_text_center(d1, 799, 1164, "18대 지표 반영", fnt(25, True), LT_INK)

    draw_text_center(d1, SW // 2, 1262, f"왜 {abs(hero['gap']):.1f}%p 차이가 날까? 핵심 데이터 공개!", fnt(31, True), LT_INK)
    draw_text_center(d1, SW // 2, 1814, "경기판단 챌린지  ·  apexjudge.com", fnt(27, True), LT_MUTED)
    s1.convert("RGB").save(os.path.join(short_dir, "short_01_hook.png"), quality=95)

    s2 = _draw_light_bg(SW, SH, is_nba)
    d2 = ImageDraw.Draw(s2)
    draw_rounded(d2, (56, 74, 344, 134), 30, accent)
    draw_text_center(d2, 200, 88, "핵심 데이터 근거", fnt(29, True), (255, 255, 255))
    mtf, _ = fit_font(d2, f"{hero['ko_h']} vs {hero['ko_a']}", SW - 420, 40, 26, True)
    d2.text((370, 82), f"{hero['ko_h']} vs {hero['ko_a']}", font=mtf, fill=LT_INK)
    sub2 = "18대 지표 슈팅 공수 · 30팀 리그 순위" if is_nba else "최근 5경기 실전 경기력 · 유효슈팅 · 기대득실"
    draw_text_center(d2, SW // 2, 166, sub2, fnt(27, True), LT_SUB)

    cy = 232
    for c in hero.get("hero_cards", [])[:3]:
        _draw_shadow_card(s2, (56, cy, SW - 56, cy + 366), 28, fill=(255, 255, 255, 252), outline=(220, 228, 238), width=2, shadow_alpha=18, offset=8)
        d2 = ImageDraw.Draw(s2)
        draw_rounded(d2, (56, cy + 20, 66, cy + 346), 5, accent)
        d2.text((92, cy + 24), _clean_ui_text(c["title"]), font=fnt(34, True), fill=LT_INK)
        bt = _clean_ui_text(c.get("badge", ""))
        if bt:
            bw = _tw(d2, bt, fnt(24, True)) + 36
            draw_rounded(d2, (SW - 86 - bw, cy + 22, SW - 86, cy + 66), 22, accent_bg, outline=accent, width=2)
            draw_text_center(d2, SW - 86 - bw // 2, cy + 30, bt, fnt(24, True), accent)

        draw_rounded(d2, (92, cy + 88, SW - 86, cy + 208), 18, (243, 250, 247), outline=(196, 232, 218), width=2)
        d2.text((118, cy + 102), f"HOME · {hero['ko_h']}", font=fnt(24, True), fill=LT_GREEN_DARK)
        hv = _clean_ui_text(c.get("h_val", "-"))
        hf2, _ = fit_font(d2, hv, SW - 240, 38, 24, True)
        d2.text((118, cy + 142), hv, font=hf2, fill=LT_INK)

        draw_rounded(d2, (92, cy + 226, SW - 86, cy + 346), 18, (243, 247, 255), outline=(196, 218, 248), width=2)
        d2.text((118, cy + 240), f"AWAY · {hero['ko_a']}", font=fnt(24, True), fill=LT_BLUE)
        av = _clean_ui_text(c.get("a_val", "-"))
        af2, _ = fit_font(d2, av, SW - 240, 38, 24, True)
        d2.text((118, cy + 280), av, font=af2, fill=LT_INK)
        cy += 396

    _draw_shadow_card(s2, (56, 1430, SW - 56, 1744), 28, fill=(255, 255, 255, 252), outline=(251, 191, 36), width=2, shadow_alpha=18, offset=8)
    d2 = ImageDraw.Draw(s2)
    draw_rounded(d2, (SW // 2 - 170, 1456, SW // 2 + 170, 1508), 26, LT_ORANGE)
    draw_text_center(d2, SW // 2, 1468, "경기 핵심 체크 변수", fnt(27, True), (255, 255, 255))

    chips = [_clean_ui_text(x) for x in hero.get("risk_chips", [])[:3] if _clean_ui_text(x)]
    tiles = []
    if is_nba:
        tiles.append(("일정 · 휴식", chips[0] if len(chips) > 0 else "양 팀 정상 휴식", LT_GREEN_BG, LT_GREEN_DARK))
        tiles.append(("결장 변수", chips[1] if len(chips) > 1 else "핵심 결장 없음", LT_ORANGE_BG, LT_ORANGE))
        tiles.append(("득점·시각 차", hero["ou_label"] if hero.get("ou_label") else f"{abs(hero['gap']):.1f}%p", LT_RED_BG, LT_RED))
    else:
        tiles.append(("핵심 변수 1", chips[0] if len(chips) > 0 else "정상 흐름", LT_GREEN_BG, LT_GREEN_DARK))
        tiles.append(("핵심 변수 2", chips[1] if len(chips) > 1 else _clean_ui_text(hero.get("mid_line", "")), LT_ORANGE_BG, LT_ORANGE))
        tiles.append(("득점·시각 차", hero["ou_label"] if hero.get("ou_label") else f"{abs(hero['gap']):.1f}%p", LT_RED_BG, LT_RED))

    tw_box = (SW - 112 - 64 - 28) // 3
    tx = 88
    for t_lbl, t_val, t_bg, t_fg in tiles:
        draw_rounded(d2, (tx, 1536, tx + tw_box, 1710), 20, t_bg, outline=t_fg, width=2)
        draw_text_center(d2, tx + tw_box // 2, 1556, t_lbl, fnt(23, True), LT_SUB)
        tvf, _ = fit_font(d2, t_val, tw_box - 28, 30, 19, True)
        draw_text_center(d2, tx + tw_box // 2, 1618, t_val, tvf, t_fg)
        tx += tw_box + 14

    draw_text_center(d2, SW // 2, 1814, "경기판단 챌린지  ·  apexjudge.com", fnt(27, True), LT_MUTED)
    s2.convert("RGB").save(os.path.join(short_dir, "short_02_data.png"), quality=95)

    s3 = _draw_light_bg(SW, SH, is_nba)
    d3 = ImageDraw.Draw(s3)
    draw_rounded(d3, (SW // 2 - 230, 108, SW // 2 + 230, 176), 34, accent)
    cta_top = f"오늘 {sport_kr} ({len(games)}경기) 분석"
    draw_text_center(d3, SW // 2, 124, cta_top, fnt(32, True), (255, 255, 255))

    ly = 236
    show_list = games[:6]
    for g_item in show_list:
        _draw_shadow_card(s3, (72, ly, SW - 72, ly + 114), 22, fill=(255, 255, 255, 252), outline=(220, 228, 238), width=2, shadow_alpha=14, offset=6)
        glh = get_logo(g_item.get("logo_h"), logo_dir, g_item["ko_h"], fallback_bg=LT_GREEN, en_name=g_item.get("en_h", ""))
        gla = get_logo(g_item.get("logo_a"), logo_dir, g_item["ko_a"], fallback_bg=LT_BLUE, en_name=g_item.get("en_a", ""))
        paste_logo(s3, glh, 138, ly + 57, 62)
        paste_logo(s3, gla, SW - 138, ly + 57, 62)
        d3 = ImageDraw.Draw(s3)
        mf, _ = fit_font(d3, f"{_short_team(g_item['ko_h'])}  vs  {_short_team(g_item['ko_a'])}", SW - 360, 34, 24, True)
        draw_text_center(d3, SW // 2, ly + 36, f"{_short_team(g_item['ko_h'])}  vs  {_short_team(g_item['ko_a'])}", mf, LT_INK)
        ly += 136

    if len(games) > 6:
        draw_text_center(d3, SW // 2, ly + 8, f"+ 외 {len(games) - 6}경기 포함 본편 수록", fnt(28, True), accent)
        ly += 54

    cta_y = max(ly + 36, 1120)
    _draw_shadow_card(s3, (56, cta_y, SW - 56, cta_y + 346), 32, fill=(255, 255, 255, 252), outline=accent, width=3, shadow_alpha=22, offset=10)
    d3 = ImageDraw.Draw(s3)
    draw_text_center(d3, SW // 2, cta_y + 44, f"전체 {len(games)}경기 상세 본편 영상은?", fnt(40, True), LT_INK)
    draw_rounded(d3, (126, cta_y + 126, SW - 126, cta_y + 218), 46, accent)
    draw_text_center(d3, SW // 2, cta_y + 150, "아래 관련 영상 링크 클릭!", fnt(36, True), (255, 255, 255))
    draw_text_center(d3, SW // 2, cta_y + 250, "전체 18대 지표 · 실시간 결장 브리핑 100% 무료", fnt(27, True), LT_SUB)
    draw_text_center(d3, SW // 2, cta_y + 294, "apexjudge.com (고정 댓글 바로가기)", fnt(26, True), accent)
    s3.convert("RGB").save(os.path.join(short_dir, "short_03_cta.png"), quality=95)


def _split_tts_chunks(clean_text, max_len=210):
    if len(clean_text) <= max_len:
        return [clean_text]
    sents = [s.strip() for s in re.split(r'(?<=[.?!다요])\s+', clean_text) if s.strip()]
    if len(sents) <= 1:
        return [clean_text]
    chunks, cur = [], ""
    for s in sents:
        if cur and len(cur) + len(s) + 1 > max_len:
            chunks.append(cur)
            cur = s
        else:
            cur = f"{cur} {s}".strip() if cur else s
    if cur:
        chunks.append(cur)
    return chunks


def _synth_gemini_tts_once(clean_text, out_mp3, api_key, voice_name="Charon"):
    url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash-preview-tts:generateContent?key={api_key}"
    payload = {
        "contents": [{"parts": [{"text": f"한국어 스포츠 데이터 분석 아나운서처럼 차분하고 신뢰감 있게 또박또박 읽어주세요:\n{clean_text}"}]}],
        "generationConfig": {
            "responseModalities": ["AUDIO"],
            "speechConfig": {"voiceConfig": {"prebuiltVoiceConfig": {"voiceName": voice_name}}}
        }
    }
    req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers={"Content-Type": "application/json"})
    last_err = None
    for attempt in range(1, 4):
        try:
            with urllib.request.urlopen(req, timeout=120) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            b64_audio = data["candidates"][0]["content"]["parts"][0]["inlineData"]["data"]
            pcm_path = out_mp3 + ".pcm"
            with open(pcm_path, "wb") as f:
                f.write(base64.b64decode(b64_audio))
            subprocess.run([
                "ffmpeg", "-y", "-f", "s16le", "-ar", "24000", "-ac", "1", "-i", pcm_path,
                "-af", "atempo=1.08,loudnorm=I=-16:TP=-1.5:LRA=11",
                "-c:a", "libmp3lame", "-b:a", "192k", "-ar", "44100", "-ac", "2", out_mp3
            ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            if os.path.exists(pcm_path):
                os.remove(pcm_path)
            return
        except Exception as e:
            last_err = e
            if attempt < 3:
                wait_s = attempt * 3
                print(f"[TTS] Gemini TTS 재시도 {attempt}/3 ({e}) -> {wait_s}초 대기")
                time.sleep(wait_s)
    raise last_err


def _synth_gemini_tts(text, out_mp3, api_key, voice_name="Charon"):
    clean_text = tts_clean(text)
    chunks = _split_tts_chunks(clean_text, max_len=210)
    if len(chunks) == 1:
        _synth_gemini_tts_once(chunks[0], out_mp3, api_key, voice_name=voice_name)
        return
    part_paths = []
    try:
        for idx, ch in enumerate(chunks):
            pp = f"{out_mp3}.part{idx}.mp3"
            _synth_gemini_tts_once(ch, pp, api_key, voice_name=voice_name)
            part_paths.append(pp)
            time.sleep(0.6)
        list_p = out_mp3 + ".list.txt"
        with open(list_p, "w", encoding="utf-8") as lf:
            for pp in part_paths:
                lf.write(f"file '{pp}'\n")
        subprocess.run([
            "ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", list_p,
            "-c:a", "libmp3lame", "-b:a", "192k", "-ar", "44100", "-ac", "2", out_mp3
        ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if os.path.exists(list_p):
            os.remove(list_p)
    finally:
        for pp in part_paths:
            if os.path.exists(pp):
                os.remove(pp)


async def synth_tts(text, out_mp3, voice="ko-KR-SunHiNeural", rate="+6%", pitch="+0Hz"):
    """v5.3: 한국어 발음이 가장 또렷하고 밝고 젊은 단일 음성(ko-KR-SunHiNeural)으로 100% 통일"""
    import edge_tts
    clean = tts_clean(text)
    last_err = None
    for attempt in range(1, 5):
        try:
            comm = edge_tts.Communicate(clean, voice, rate=rate, pitch=pitch)
            await comm.save(out_mp3)
            await asyncio.sleep(0.35)
            return
        except Exception as e:
            last_err = e
            print(f"[TTS] edge-tts ({voice}) 재시도 {attempt}/4 ({e})")
            await asyncio.sleep(2.0 * attempt)
    raise last_err


def get_dur(audio_path):
    res = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", audio_path],
        capture_output=True, text=True, check=True
    )
    return float(res.stdout.strip())


def render_motion_segment_mp4(frame_fn, audio_mp3, out_mp4, tmp_dir, motion_sec=1.0, fps=24):
    dur = get_dur(audio_mp3)
    # 24fps 프레임 경계에 맞춰 정확한 길이로 반올림 -> concat 시 누적 A/V 싱크 오차 0.00초!
    total_dur = round(max(dur + 0.45, motion_sec + 0.25) * fps) / fps
    os.makedirs(tmp_dir, exist_ok=True)

    n_frames = max(2, int(round(motion_sec * fps)))
    for fi in range(n_frames):
        p = fi / (n_frames - 1)
        im = frame_fn(p)
        im.save(os.path.join(tmp_dir, f"f_{fi:03d}.jpg"), quality=92)
    last_jpg = os.path.join(tmp_dir, f"f_{n_frames - 1:03d}.jpg")

    mot_mp4 = os.path.join(tmp_dir, "mot.mp4")
    tail_mp4 = os.path.join(tmp_dir, "tail.mp4")
    tail_dur = max(1.0 / fps, total_dur - (n_frames / fps))

    subprocess.run([
        "ffmpeg", "-y", "-framerate", str(fps), "-i", os.path.join(tmp_dir, "f_%03d.jpg"),
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-r", str(fps), mot_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    subprocess.run([
        "ffmpeg", "-y", "-loop", "1", "-t", f"{tail_dur:.6f}", "-i", last_jpg,
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-r", str(fps), tail_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    clist = os.path.join(tmp_dir, "c.txt")
    with open(clist, "w") as cf:
        cf.write(f"file '{mot_mp4}'\nfile '{tail_mp4}'\n")

    vid_only = os.path.join(tmp_dir, "vid.mp4")
    subprocess.run([
        "ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", clist, "-c", "copy", vid_only
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    # 핵심 싱크 수정: 실제 인코딩된 vid_only 길이를 ffprobe로 실측 후 오디오를 정확히 그 길이까지 무음 패딩(apad)
    exact_vid_dur = get_dur(vid_only)
    subprocess.run([
        "ffmpeg", "-y", "-i", vid_only, "-i", audio_mp3,
        "-af", f"apad=whole_dur={exact_vid_dur:.6f}",
        "-c:v", "copy", "-c:a", "aac", "-b:a", "192k", "-ar", "44100", "-ac", "2",
        "-t", f"{exact_vid_dur:.6f}", out_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return exact_vid_dur


def render_static_segment_mp4(img_path, audio_mp3, out_mp4, fps=24):
    dur = get_dur(audio_mp3)
    exact_dur = round((dur + 0.45) * fps) / float(fps)
    subprocess.run([
        "ffmpeg", "-y", "-loop", "1", "-framerate", str(fps), "-t", f"{exact_dur:.6f}", "-i", img_path,
        "-i", audio_mp3,
        "-vf", f"fade=t=in:st=0:d=0.22:color=0xF2F7FA,fade=t=out:st={max(0, exact_dur - 0.18):.3f}:d=0.18:color=0xF2F7FA",
        "-af", f"apad=whole_dur={exact_dur:.6f}",
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-r", str(fps),
        "-c:a", "aac", "-b:a", "192k", "-ar", "44100", "-ac", "2",
        "-t", f"{exact_dur:.6f}", out_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return exact_dur


async def build_shorts_video(games, sport, date_label, thumb_hook, out_root, work, logo_dir, file_tag=""):
    short_dir = os.path.join(work, "shorts_slides")
    short_aud = os.path.join(work, "shorts_audio")
    short_clp = os.path.join(work, "shorts_clips")
    os.makedirs(short_dir, exist_ok=True)
    os.makedirs(short_aud, exist_ok=True)
    os.makedirs(short_clp, exist_ok=True)

    render_shorts_graphics(games, sport, date_label, thumb_hook, short_dir, logo_dir)
    hero = max(games, key=lambda x: abs(x.get("gap", 0)))
    sport_kr = "NBA" if sport == "nba" else "유럽 축구"
    date_spoken = format_date_range_ko(games, date_label, spoken=True)
    date_short = format_date_range_short(games, date_label)

    t1 = f"{date_spoken} {sport_kr} 빅매치, {wa_gwa(hero['ko_h'])} {hero['ko_a']}! 시장은 {hero['fav_name']} 승률을 {hero['fav_shin']:.0f}퍼센트로 보지만 AI는 {hero['fav_mod']:.0f}퍼센트로 {abs(hero['gap']):.1f}퍼센트포인트 다르게 판단했습니다."
    t2 = hero.get("script_b") or hero["script"]
    t3 = f"전체 {len(games)}경기 핵심 정리 본편은 아래 관련 영상에서, 무료 18대 지표는 고정 댓글 경기판단 챌린지에서 바로 확인하세요."

    segs = [
        ("short_01_hook.png", "sh_01.mp3", t1),
        ("short_02_data.png", "sh_02.mp3", t2),
        ("short_03_cta.png", "sh_03.mp3", t3),
    ]
    clist = os.path.join(short_clp, "concat.txt")
    total_sh = 0.0
    with open(clist, "w") as cf:
        for i, (img_n, aud_n, txt) in enumerate(segs):
            ap = os.path.join(short_aud, aud_n)
            await synth_tts(txt, ap)
            cp = os.path.join(short_clp, f"sh_{i:02d}.mp4")
            d = render_static_segment_mp4(os.path.join(short_dir, img_n), ap, cp, fps=24)
            total_sh += d
            cf.write(f"file '{cp}'\n")

    suffix = f"_{file_tag}" if file_tag else ""
    out_shorts = os.path.join(out_root, f"apexjudge_{sport}_{date_label}{suffix}_shorts.mp4")
    subprocess.run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", clist, "-c", "copy", out_shorts],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    sh_title = f"[{date_short} {sport_kr} 쇼츠] {hero['ko_h']} vs {hero['ko_a']} | AI가 {abs(hero['gap']):.1f}%p 다르게 본 핵심 이유 #Shorts"
    sh_tags = f"#{sport_kr.replace(' ', '')} #Shorts #AI스포츠분석 #경기판단챌린지 #ApexJudge"
    return out_shorts, total_sh, sh_title, sh_tags


async def build_video(sport, max_games, out_root, window_mode="auto"):
    os.makedirs(out_root, exist_ok=True)
    api = NBA_API if sport == "nba" else SOCCER_API
    raw = fetch_json(api)
    eff_max = 0 if (not max_games or max_games == 5) else max_games
    selected, eff_window = select_upcoming_games(raw, sport, max_games=eff_max, window_mode=window_mode)
    if not selected:
        print(f"해당 구간({eff_window})에 예정된 {sport} 경기가 없습니다.")
        return

    used_closers = set()
    games = [normalize_game(m, sport, idx=i, used_closers=used_closers) for i, m in enumerate(selected, 1)]
    # v5.0: 경기별 핵심 1~2포인트 추출 + 비반복 아키타입 대본 + Gemini 2.5 Flash 배치 해설 강화
    for i, g in enumerate(games, 1):
        _analyze_match_core(g, i)

    date_label = games[0]["date_full"]
    date_range_ko = format_date_range_ko(games, date_label)
    date_range_spoken = format_date_range_ko(games, date_label, spoken=True)
    win_label_ko = format_window_label_ko(eff_window) if sport == "soccer" else ""
    file_tag = eff_window if (sport == "soccer" and eff_window in ("sat_sun", "sun_tue")) else ""
    suffix = f"_{file_tag}" if file_tag else ""

    enhance_scripts_with_gemini(games, sport, date_range_ko, win_label_ko)
    thumb_hook, title_main, title_alts = generate_curiosity_titles(games, sport, date_label, window_mode=eff_window)

    work = tempfile.mkdtemp(prefix=f"aj_v52_{sport}_")
    slide_dir = os.path.join(work, "slides")
    audio_dir = os.path.join(work, "audio")
    clip_dir = os.path.join(work, "clips")
    logo_dir = os.path.join(work, "logos")
    for d in (slide_dir, audio_dir, clip_dir, logo_dir):
        os.makedirs(d, exist_ok=True)

    thumb_path = os.path.join(out_root, f"apexjudge_{sport}_{date_label}{suffix}_thumb.png")
    render_thumbnail_v2(games, sport, date_label, thumb_hook, thumb_path, logo_dir)
    dev_img_p = os.path.join(slide_dir, "slide_00_dev.png")
    render_dev_slide(games, sport, date_label, thumb_hook, dev_img_p)
    outro_img_p = os.path.join(slide_dir, "slide_99_outro.png")
    render_outro_slide(sport, outro_img_p)

    ip = _asset_path("intro_illus_nba.png" if sport == "nba" else "intro_illus_soccer.png")
    illus_cache = Image.open(ip).convert("RGBA").resize((800, 800), Image.LANCZOS) if ip else None

    sport_kr = "NBA" if sport == "nba" else "유럽 축구"
    focus_kr = "18대 지표와 30팀 순위, AI 득점 패턴" if sport == "nba" else "18대 지표 중 경기마다 꼭 봐야 할 핵심 1~2가지"
    dev_intro_path = _asset_path("dev_intro.mp3")

    clip_paths = []
    chapters = []
    cur_t = 0.0

    win_spoken = f" {format_window_spoken_ko(eff_window)}" if (sport == 'soccer' and format_window_spoken_ko(eff_window)) else ""
    if dev_intro_path:
        cp0 = os.path.join(clip_dir, "clip_00_dev.mp4")
        d0 = render_static_segment_mp4(dev_img_p, dev_intro_path, cp0)
        clip_paths.append(cp0)
        chapters.append("00:00 개발자 브리핑 안내")
        cur_t += d0
        intro_tts = f"{date_range_spoken} {tts_clean(sport_kr)}{win_spoken} {len(games)}경기, 복잡한 지표 대신 경기마다 가장 중요한 핵심 포인트만 콕 짚어 정리해 드립니다."
    else:
        intro_tts = f"안녕하세요, 경기판단 챌린지입니다. {date_range_spoken} {tts_clean(sport_kr)}{win_spoken} {len(games)}경기, 경기마다 꼭 봐야 할 핵심 포인트만 빠르게 짚어드립니다."

    aud_intro = os.path.join(audio_dir, "seg_00_intro.mp3")
    await synth_tts(intro_tts, aud_intro)
    mm, ss = divmod(int(round(cur_t)), 60)
    chapters.append(f"{mm:02d}:{ss:02d} {date_range_ko} {sport_kr} 핵심 요약 ({len(games)}경기)")
    cp_intro = os.path.join(clip_dir, "clip_00_intro.mp4")
    d_intro = render_motion_segment_mp4(
        lambda p: render_intro_overview_frame(games, sport, date_label, logo_dir, progress=p, illus_cache=illus_cache),
        aud_intro, cp_intro, os.path.join(clip_dir, "m_00"), motion_sec=1.0, fps=24
    )
    clip_paths.append(cp_intro)
    cur_t += d_intro

    for i, g in enumerate(games, 1):
        mm, ss = divmod(int(round(cur_t)), 60)
        chapters.append(f"{mm:02d}:{ss:02d} {i}경기 · {g['ko_h']} vs {g['ko_a']}")

        ord_str = ORDINALS_KO[i - 1] if (i - 1) < len(ORDINALS_KO) else f"{i}번째"
        aud_a = os.path.join(audio_dir, f"seg_{i:02d}_a.mp3")
        await synth_tts(f"{ord_str} 경기, {g['script_a']}", aud_a)
        cp_a = os.path.join(clip_dir, f"clip_{i:02d}_a.mp4")
        da = render_motion_segment_mp4(
            lambda p, _g=g, _i=i: render_slide_a_frame(_g, _i, len(games), logo_dir, progress=p),
            aud_a, cp_a, os.path.join(clip_dir, f"m_{i:02d}_a"), motion_sec=1.0, fps=24
        )
        clip_paths.append(cp_a)
        cur_t += da

        aud_b = os.path.join(audio_dir, f"seg_{i:02d}_b.mp3")
        await synth_tts(g["script_b"], aud_b)
        cp_b = os.path.join(clip_dir, f"clip_{i:02d}_b.mp4")
        db = render_motion_segment_mp4(
            lambda p, _g=g, _i=i: render_slide_b_frame(_g, _i, len(games), logo_dir, progress=p),
            aud_b, cp_b, os.path.join(clip_dir, f"m_{i:02d}_b"), motion_sec=1.0, fps=24
        )
        clip_paths.append(cp_b)
        cur_t += db

    aud_out = os.path.join(audio_dir, "seg_99_outro.mp3")
    await synth_tts(
        "오늘 다룬 전 경기의 상세 18대 지표와 실시간 결장 브리핑은 경기판단 챌린지 웹사이트에서 100퍼센트 무료로 확인하실 수 있습니다. 고정 댓글 링크에서 바로 확인해 보세요. 감사합니다.",
        aud_out
    )
    mm, ss = divmod(int(round(cur_t)), 60)
    chapters.append(f"{mm:02d}:{ss:02d} 무료 18대 지표 확인 안내")
    cp_out = os.path.join(clip_dir, "clip_99_outro.mp4")
    render_static_segment_mp4(outro_img_p, aud_out, cp_out)
    clip_paths.append(cp_out)

    concat_txt = os.path.join(clip_dir, "concat_all.txt")
    with open(concat_txt, "w") as cf:
        for cp in clip_paths:
            cf.write(f"file '{cp}'\n")
    out_mp4 = os.path.join(out_root, f"apexjudge_{sport}_{date_label}{suffix}.mp4")
    subprocess.run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", concat_txt, "-c", "copy", out_mp4],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    out_shorts, sh_dur, sh_title, sh_tags = await build_shorts_video(games, sport, date_label, thumb_hook, out_root, work, logo_dir, file_tag=file_tag)

    win_desc = f" ({win_label_ko})" if win_label_ko else ""
    upload_txt = os.path.join(out_root, f"apexjudge_{sport}_{date_label}{suffix}_youtube_upload.txt")
    with open(upload_txt, "w", encoding="utf-8") as uf:
        uf.write(f"[롱폼 추천 제목]\n{title_main}\n\n")
        uf.write("[대안 제목]\n" + "\n".join(f"- {t}" for t in title_alts) + "\n\n")
        uf.write("[롱폼 설명란]\n")
        uf.write("데이터로 스포츠를 읽는 경기판단 챌린지(ApexJudge)입니다.\n")
        uf.write(f"{date_range_ko}{win_desc} {sport_kr} {len(games)}경기를 {focus_kr} 중심으로 핵심만 정리했습니다.\n\n")
        uf.write("▶ 무료 전체 18대 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write("▶ 100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터 연구소\n")
        uf.write("▶ 네이버 블로그(The라운드): https://blog.naver.com/apexjudge\n\n")
        uf.write("[타임라인]\n" + "\n".join(chapters) + "\n\n")
        uf.write("※ 본 영상은 스포츠 경기 데이터 분석 및 관전 정보 제공을 목적으로 합니다.\n")
        uf.write(f"#{sport_kr.replace(' ', '')} #스포츠데이터 #AI분석 #경기판단챌린지 #ApexJudge\n\n")
        uf.write("[고정 댓글]\n")
        if sport == "nba":
            uf.write("오늘 다룬 전 경기의 18대 AI 퀀트 지표와 30팀 리그 순위·AI 득점 패턴·실시간 결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        else:
            uf.write("오늘 다룬 전 경기의 18대 AI 퀀트 지표와 최근 5경기 실전 데이터·확정 선발·결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")
        uf.write("※ 경기판단 챌린지는 금전 거래나 사행성과 전혀 무관한 100% 무료 순수 AI 스포츠 데이터 분석 사이트입니다.\n\n")
        uf.write("============================================================\n")
        uf.write(f"[쇼츠(Shorts) 전용 업로드 정보 · 세로 9:16 · 약 {sh_dur:.0f}초]\n")
        uf.write("============================================================\n")
        uf.write(f"[쇼츠 제목]\n{sh_title}\n\n")
        uf.write("[쇼츠 설명란]\n")
        uf.write(f"{date_range_ko}{win_desc} {sport_kr} 핵심 빅매치 30초 AI 데이터 요약입니다.\n")
        uf.write(f"전체 {len(games)}경기 핵심 정리 본편은 관련 영상에서 확인하세요!\n")
        uf.write("▶ 무료 전체 18대 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write(f"{sh_tags}\n\n")
        uf.write("[쇼츠 고정 댓글]\n")
        uf.write("전체 경기 18대 AI 지표와 실시간 결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")

    print(f"[LOGO] summary: real={_LOGO_STATS['real']}, fallback={_LOGO_STATS['fallback']}, missing={_LOGO_STATS['failed_keys']}")
    print("v5.2 완료!", out_mp4, out_shorts, thumb_path, upload_txt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sport", choices=["nba", "soccer"], default="nba")
    ap.add_argument("--max-games", type=int, default=0)
    ap.add_argument("--window", choices=["auto", "sat_sun", "sun_tue", "all"], default="auto")
    ap.add_argument("--out-dir", default="yt_output")
    args = ap.parse_args()
    asyncio.run(build_video(args.sport, args.max_games, args.out_dir, window_mode=args.window))


if __name__ == "__main__":
    main()
