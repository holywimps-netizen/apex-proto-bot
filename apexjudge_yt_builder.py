#!/usr/bin/env python3
"""
ApexJudge (경기판단 챌린지) YouTube 1-Click Auto Video Builder v2.0 (Mobile-First White Report)
- Fetches live upcoming NBA / European Soccer matches from apexjudge.com API
- Mobile-First White Research Report design matching apexjudge.com UI (2-column wide cards, 30~64px big type)
  * NBA accent: Court Orange (#EA580C) + Deep Navy
  * Soccer accent: Deep Royal Blue (#2563EB) + Emerald (#059669)
- Synthesizes free Korean neural TTS narration via edge-tts (ko-KR-InJoonNeural)
- Assembles synced Full-HD MP4 + 1280x720 White Thumbnail + ready-to-paste YouTube upload text

Usage:
  python apexjudge_yt_builder.py --sport nba --max-games 5
  python apexjudge_yt_builder.py --sport soccer --max-games 5
"""

import argparse
import asyncio
import datetime
import json
import os
import subprocess
import base64
import urllib.request
import wave
from io import BytesIO

from PIL import Image, ImageDraw, ImageFont

try:
    import edge_tts
except ImportError:
    edge_tts = None

UA = "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
API_URLS = {
    "nba": "https://apexjudge.com/api/nba/matches",
    "soccer": "https://apexjudge.com/api/soccer/matches",
}

# ApexJudge Mobile-First White Research Report Palette
BG = (242, 245, 250)
CARD = (255, 255, 255)
BORDER = (212, 222, 234)
NAVY = (15, 23, 42)
SLATE = (62, 76, 96)
ORANGE = (234, 88, 12)
ORANGE_BG = (255, 247, 237)
BLUE = (37, 99, 235)
BLUE_BG = (239, 246, 255)
EMERALD = (5, 150, 105)
EMERALD_BG = (236, 253, 245)
AMBER_BG = (255, 251, 235)
AMBER_BD = (245, 158, 11)
AMBER_TX = (180, 83, 9)
RED = (220, 38, 38)

NBA_KO = {
    "Atlanta Hawks": "애틀랜타", "Boston Celtics": "보스턴", "Brooklyn Nets": "브루클린",
    "Charlotte Hornets": "샬럿", "Chicago Bulls": "시카고", "Cleveland Cavaliers": "클리블랜드",
    "Dallas Mavericks": "댈러스", "Denver Nuggets": "덴버", "Detroit Pistons": "디트로이트",
    "Golden State Warriors": "골든스테이트", "Houston Rockets": "휴스턴", "Indiana Pacers": "인디애나",
    "LA Clippers": "LA 클리퍼스", "Los Angeles Clippers": "LA 클리퍼스",
    "Los Angeles Lakers": "LA 레이커스", "LA Lakers": "LA 레이커스",
    "Memphis Grizzlies": "멤피스", "Miami Heat": "마이애미", "Milwaukee Bucks": "밀워키",
    "Minnesota Timberwolves": "미네소타", "New Orleans Pelicans": "뉴올리언스",
    "New York Knicks": "뉴욕 닉스", "Oklahoma City Thunder": "오클라호마시티",
    "Orlando Magic": "올랜도", "Philadelphia 76ers": "필라델피아", "Phoenix Suns": "피닉스",
    "Portland Trail Blazers": "포틀랜드", "Sacramento Kings": "새크라멘토",
    "San Antonio Spurs": "샌안토니오", "Toronto Raptors": "토론토",
    "Utah Jazz": "유타", "Washington Wizards": "워싱턴",
}



ORDINALS_KO = ["첫 번째", "두 번째", "세 번째", "네 번째", "다섯 번째", "여섯 번째", "일곱 번째"]
COUNTS_KO = {1: "한", 2: "두", 3: "세", 4: "네", 5: "다섯", 6: "여섯", 7: "일곱"}

def has_batchim(word):
    if not word:
        return False
    ch = word.strip()[-1]
    code = ord(ch)
    if 0xAC00 <= code <= 0xD7A3:
        return (code - 0xAC00) % 28 != 0
    return False

def wa_gwa(word):
    return f"{word}과" if has_batchim(word) else f"{word}와"

def tts_clean(text):
    return (
        text.replace("LA ", "엘에이 ")
            .replace("LA레이커스", "엘에이 레이커스")
            .replace("LA클리퍼스", "엘에이 클리퍼스")
            .replace("NBA", "엔비에이")
    )

def format_date_ko(date_str):
    try:
        parts = date_str.split("-")
        return f"{int(parts[1])}월 {int(parts[2])}일"
    except Exception:
        return date_str

def find_korean_fonts():
    candidates_bold = [
        "/usr/share/fonts/opentype/noto/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/truetype/noto/NotoSansCJK-Bold.ttc",
        "/usr/share/fonts/noto-cjk/NotoSansCJK-Bold.ttc",
        "C:/Windows/Fonts/malgunbd.ttf",
        "/System/Library/Fonts/AppleSDGothicNeo.ttc",
    ]
    candidates_reg = [
        "/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc",
        "/usr/share/fonts/truetype/noto/NotoSansCJK-Regular.ttc",
        "/usr/share/fonts/noto-cjk/NotoSansCJK-Regular.ttc",
        "C:/Windows/Fonts/malgun.ttf",
        "/System/Library/Fonts/AppleSDGothicNeo.ttc",
    ]
    fb = next((p for p in candidates_bold if os.path.exists(p)), None)
    fr = next((p for p in candidates_reg if os.path.exists(p)), fb)
    if not fb:
        raise FileNotFoundError("한글 폰트(NotoSansCJK 또는 맑은 고딕)를 찾을 수 없습니다.")
    return fb, fr


FONT_BOLD, FONT_REG = find_korean_fonts()


def fnt(size, bold=True):
    return ImageFont.truetype(FONT_BOLD if bold else FONT_REG, size)


def fetch_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=20) as r:
        return json.loads(r.read().decode("utf-8"))


def get_logo(url, cache_dir, key):
    if not url:
        return None
    cache = os.path.join(cache_dir, f"{key}.png")
    if os.path.exists(cache):
        return Image.open(cache).convert("RGBA")
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=10) as r:
            im = Image.open(BytesIO(r.read())).convert("RGBA")
        im.save(cache)
        return im
    except Exception:
        return None


def paste_logo(canvas, logo, cx, cy, size):
    if logo is None:
        return
    im = logo.copy()
    im.thumbnail((size, size), Image.LANCZOS)
    canvas.paste(im, (int(cx - im.width / 2), int(cy - im.height / 2)), im)


def draw_rounded(draw, box, r, fill, outline=None, width=1):
    draw.rounded_rectangle(box, radius=r, fill=fill, outline=outline, width=width)


def draw_text_center(draw, cx, y, text, font, fill):
    bbox = draw.textbbox((0, 0), text, font=font)
    draw.text((cx - (bbox[2] - bbox[0]) / 2, y), text, font=font, fill=fill)


def draw_text_right(draw, rx, y, text, font, fill):
    bbox = draw.textbbox((0, 0), text, font=font)
    draw.text((rx - (bbox[2] - bbox[0]), y), text, font=font, fill=fill)


def _parse_soccer_utc_ms(m):
    if m.get("utcMs"):
        return int(m["utcMs"])
    ko_str = str(m.get("kickoff_kst") or "").strip()
    if not ko_str:
        return 0
    try:
        date_p, time_p = ko_str.split(" ", 1)
        y, mo, d = map(int, date_p.split("-"))
        hh, mm = map(int, time_p.split(":")[:2])
        kst = datetime.timezone(datetime.timedelta(hours=9))
        dt = datetime.datetime(y, mo, d, hh, mm, tzinfo=kst)
        return int(dt.timestamp() * 1000)
    except Exception:
        return 0


def select_upcoming_games(raw, sport, max_games=5):
    matches = raw if isinstance(raw, list) else raw.get("matches", [])
    now_ms = int(datetime.datetime.now(datetime.timezone.utc).timestamp() * 1000)
    if sport == "nba":
        upcoming = [m for m in matches if (m.get("utcMs") or 0) > now_ms and not m.get("score_raw")]
        upcoming.sort(key=lambda x: x.get("utcMs", 0))
        if not upcoming:
            return []
        first_ms = upcoming[0]["utcMs"]
        pool = [m for m in upcoming if m["utcMs"] - first_ms <= 24 * 3600 * 1000]
        def interest_score(m):
            shin = float(m.get("shin_h") or 50)
            mod = float(m.get("model_win_h") or shin)
            inj = len(m.get("injuries_h") or []) + len(m.get("injuries_a") or [])
            return abs(shin - mod) * 2.0 + min(inj, 8)
        selected = sorted(pool, key=interest_score, reverse=True)[:max_games]
        selected.sort(key=lambda x: x.get("utcMs", 0))
        return selected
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
            return []
        # Take the upcoming slate (up to 7 days if only a few games in first day, prefer rich 5-game slate)
        first_ms = upcoming[0]["_utcMs"]
        # Only include matches in the current 48h slate — never force-pad with next week's games
        pool = [m for m in upcoming if m["_utcMs"] - first_ms <= 48 * 3600 * 1000]
        def interest_score_s(m):
            met = m.get("metrics") or {}
            shin = float((met.get("shin_fair_prob") or {}).get("home") or 33)
            dc = float((met.get("dixon_coles") or {}).get("home") or shin)
            elo = met.get("club_elo") or {}
            elo_sum = float(elo.get("home") or 1500) + float(elo.get("away") or 1500)
            return abs(shin - dc) * 2.5 + (elo_sum - 3000) / 80.0
        selected = sorted(pool, key=interest_score_s, reverse=True)[:max_games]
        selected.sort(key=lambda x: x["_utcMs"])
        return selected


def normalize_game(m, sport):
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
        fat = []
        if m.get("b2b_h"):
            fat.append(f"{ko_h} 백투백")
        if m.get("b2b_a"):
            fat.append(f"{ko_a} 백투백")
        fat_str = " · ".join(fat) if fat else "양 팀 정상 휴식"
        gap = round(abs(shin_h - mod_h), 1)
        return {
            "ko_h": ko_h, "ko_a": ko_a, "time": hhmm, "date_full": t_str.split(" ")[0],
            "logo_h": m.get("logo_h"), "logo_a": m.get("logo_a"),
            "rec_h": m.get("stand_h", ""), "rec_a": m.get("stand_a", ""),
            "shin_h": shin_h, "shin_a": shin_a, "mod_h": mod_h, "mod_a": mod_a,
            "mid_line": f"{m.get('total_line', '-')} (예상 {m.get('proj_h', '-')}:{m.get('proj_a', '-')})",
            "m1_label": "순효율 (NetRtg)", "m1_val": f"{m.get('netrtg_h', '-')}  vs  {m.get('netrtg_a', '-')}",
            "m2_label": "3점슛 비중 (3PAr)", "m2_val": f"{m.get('tpar_h', '-')}%  vs  {m.get('tpar_a', '-')}%",
            "right_l1": fat_str,
            "right_l2": f"홈 결장 {len(inj_h)}명  ·  원정 결장 {len(inj_a)}명",
            "alert": f"▲ 변수 체크 · AI-시장 {gap}%p 격차 · 결장 {len(inj_h)+len(inj_a)}명",
            "point": f"시장과 AI 간 {gap}%p 시각 차 — {'체력 피로 및 ' if fat else ''}결장 변수 체크 필수",
            "tag": f"AI 격차 {gap}%p!" if gap >= 6.0 else f"결장 {len(inj_h)+len(inj_a)}명 변수",
            "hot": gap >= 6.0,
            "script": (
                f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}의 맞대결입니다. "
                f"시장 기대 승률은 {tts_clean(ko_h)} {shin_h:.1f}퍼센트, AI 효율 모델은 {mod_h:.1f}퍼센트로 분석했습니다. "
                f"일정은 {tts_clean(fat_str)} 상태이며, 결장자는 홈 {len(inj_h)}명, 원정 {len(inj_a)}명입니다. "
                f"초반 수비 집중력과 외곽 슛 흐름이 핵심 관전 포인트입니다."
            ),
        }
    else:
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
        avg_xg = xg_obj.get("season_avg") or {}
        xga_obj = xg_obj.get("xga") or {}
        ppda_obj = met.get("ppda") or {}
        rest_obj = met.get("rest") or {}
        elo_obj = met.get("club_elo") or {}
        ce_obj = m.get("counter_exposure") or {}
        ce_h = (ce_obj.get("home") or {}).get("grade_ko", "보통")
        ce_a = (ce_obj.get("away") or {}).get("grade_ko", "보통")
        vol_obj = m.get("volatility_alert") or {}
        vol_badge = vol_obj.get("badge_label_ko") or ""

        shin_h = float(shin_obj.get("home") or m.get("shin_h") or 33.3)
        shin_d = float(shin_obj.get("draw") or 25.0)
        shin_a = float(shin_obj.get("away") or m.get("shin_a") or 33.3)
        mod_h = float(dc_obj.get("home") or m.get("dc_h") or shin_h)
        mod_d = float(dc_obj.get("draw") or 25.0)
        mod_a = float(dc_obj.get("away") or m.get("dc_a") or shin_a)
        gap = round(abs(shin_h - mod_h), 1)
        raw_lg = str(m.get("league") or "유럽축구")
        lg_map = {"La Liga - Spain": "라리가", "La Liga": "라리가", "Premier League": "EPL", "Bundesliga": "분데스리가", "Serie A": "세리에A", "Ligue 1": "리그1", "UCL": "UCL"}
        lg = lg_map.get(raw_lg, raw_lg)
        over25 = dc_obj.get("over_2_5", "-")
        alert_txt = f"▲ {vol_badge} · " if vol_badge else "▲ 변수 체크 · "
        alert_txt += f"AI-시장 {gap}%p 격차 · {lg}"
        return {
            "ko_h": ko_h, "ko_a": ko_a, "time": raw_t, "date_full": date_full,
            "logo_h": m.get("logo_h"), "logo_a": m.get("logo_a"),
            "rec_h": f"Elo {elo_obj.get('home', '-')}", "rec_a": f"Elo {elo_obj.get('away', '-')}",
            "shin_h": shin_h, "shin_d": shin_d, "shin_a": shin_a, "mod_h": mod_h, "mod_d": mod_d, "mod_a": mod_a,
            "mid_line": f"예상 xG  {exp_xg.get('home', '-')} : {exp_xg.get('away', '-')}",
            "m1_label": "AI 예상 xG", "m1_val": f"{exp_xg.get('home', '-')}  vs  {exp_xg.get('away', '-')}",
            "m2_label": "시즌 평균 xG", "m2_val": f"{avg_xg.get('home', '-')}  vs  {avg_xg.get('away', '-')}",
            "right_l1": f"직전 휴식 {rest_obj.get('home_hours', '-')}h vs {rest_obj.get('away_hours', '-')}h",
            "right_l2": f"역습 노출 {ce_h} / {ce_a} · 2.5오버 {over25}%",
            "alert": alert_txt,
            "point": f"시장 승률과 딕슨-콜스 AI 모델의 {gap}%p 격차 · PPDA({ppda_obj.get('home', '-')}/{ppda_obj.get('away', '-')}) 상성 주목",
            "tag": f"AI 격차 {gap}%p!" if gap >= 6.0 else lg,
            "hot": gap >= 6.0,
            "script": (
                f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}의 경기입니다. "
                f"시장 기대 승률은 홈 {tts_clean(ko_h)} {shin_h:.1f}퍼센트, 무승부 {shin_d:.1f}퍼센트, 원정 {tts_clean(ko_a)} {shin_a:.1f}퍼센트이며, "
                f"AI 딕슨 콜스 모델은 홈 {mod_h:.1f}퍼센트, 무승부 {mod_d:.1f}퍼센트, 원정 {mod_a:.1f}퍼센트로 분석했습니다. "
                f"예상 기대득점은 {exp_xg.get('home', 0)} 대 {exp_xg.get('away', 0)}이며, 전방 압박과 역습 노출도가 핵심 관전 포인트입니다."
            ),
        }


def render_all_graphics(games, sport, out_dir, slide_dir, logo_dir):
    is_nba = (sport == "nba")
    accent = ORANGE if is_nba else BLUE
    accent_bg = ORANGE_BG if is_nba else BLUE_BG
    accent_bd = (253, 186, 116) if is_nba else (147, 197, 253)
    sport_badge = "NBA" if is_nba else "축구"
    sport_kr = "NBA" if is_nba else "유럽 축구"
    metric_cnt = "16대" if is_nba else "18대"
    date_label = games[0]["date_full"] if games else datetime.date.today().isoformat()

    logos = [(get_logo(g["logo_h"], logo_dir, f"h_{i}"), get_logo(g["logo_a"], logo_dir, f"a_{i}")) for i, g in enumerate(games)]

    # Optional Developer Voice Intro Slide (1920x1080)
    dev_img = Image.new("RGB", (1920, 1080), BG)
    dd = ImageDraw.Draw(dev_img)
    dd.rectangle([0, 0, 1920, 16], fill=accent)
    draw_rounded(dd, [620, 120, 1300, 194], 37, NAVY)
    draw_text_center(dd, 960, 136, "APEXJUDGE · 경기판단 챌린지", fnt(38), (255, 255, 255))
    draw_text_center(dd, 960, 265, f"{date_label[5:]} {sport_kr} AI 데이터 리포트", fnt(76), NAVY)
    draw_rounded(dd, [260, 420, 1660, 740], 28, CARD, outline=BORDER, width=3)
    draw_text_center(dd, 960, 468, "개발자 브리핑 안내", fnt(42), accent)
    draw_text_center(dd, 960, 548, "모든 경기 지표가 AI 데이터로 분석되는 만큼,", fnt(40), NAVY)
    draw_text_center(dd, 960, 616, "오늘 브리핑도 AI 음성으로 핵심만 빠르게 전해드립니다.", fnt(40), NAVY)
    draw_rounded(dd, [420, 810, 1500, 910], 50, BLUE_BG, outline=(147, 197, 253), width=3)
    draw_text_center(dd, 960, 838, "100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터", fnt(34), BLUE)
    dev_img.save(os.path.join(slide_dir, "slide_00_dev.png"))

    # Intro (1920x1080 Mobile-First)
    img = Image.new("RGB", (1920, 1080), BG)
    draw = ImageDraw.Draw(img)
    draw.rectangle([0, 0, 1920, 14], fill=accent)
    draw.rectangle([0, 14, 1920, 215], fill=NAVY)
    draw_rounded(draw, [70, 42, 340, 104], 14, accent)
    draw_text_center(draw, 205, 53, date_label[5:], fnt(34), (255, 255, 255))
    draw.text((370, 44), f"{sport_kr} 핵심 {len(games)}경기 AI 데이터 리포트", font=fnt(54), fill=(255, 255, 255))
    draw.text((70, 134), f"경기판단 챌린지 (apexjudge.com)  ·  {metric_cnt} AI 퀀트 지표 & 6축 변수 경보", font=fnt(32), fill=(203, 213, 225))

    for i, g in enumerate(games):
        y = 248 + i * 154
        draw_rounded(draw, [70, y, 1850, y + 136], 18, CARD, outline=BORDER, width=2)
        draw_rounded(draw, [98, y + 32, 260, y + 104], 12, accent_bg, outline=accent_bd, width=2)
        draw_text_center(draw, 179, y + 46, g["time"], fnt(36), accent)
        paste_logo(img, logos[i][0], 340, y + 68, 94)
        draw.text((410, y + 38), g["ko_h"], font=fnt(44), fill=NAVY)
        draw_rounded(draw, [730, y + 40, 822, y + 96], 12, NAVY)
        draw_text_center(draw, 776, y + 49, "VS", fnt(32), (255, 255, 255))
        paste_logo(img, logos[i][1], 900, y + 68, 94)
        draw.text((970, y + 38), g["ko_a"], font=fnt(44), fill=NAVY)
        if g["hot"]:
            draw_rounded(draw, [1380, y + 28, 1820, y + 108], 14, RED)
            draw_text_center(draw, 1600, y + 47, g["tag"], fnt(34), (255, 255, 255))
        else:
            draw_rounded(draw, [1380, y + 28, 1820, y + 108], 14, BLUE_BG, outline=(147, 197, 253), width=2)
            draw_text_center(draw, 1600, y + 47, g["tag"], fnt(34), BLUE)

    draw.text((70, 1026), "apexjudge.com  |  금전 거래·사행성 무관 · 100% 무료 순수 스포츠 데이터", font=fnt(28), fill=SLATE)
    img.save(os.path.join(slide_dir, "slide_00_intro.png"))

    # Game Slides (1920x1080 Mobile-First 2-Card Wide Layout)
    for i, g in enumerate(games):
        img = Image.new("RGB", (1920, 1080), BG)
        draw = ImageDraw.Draw(img)
        draw.rectangle([0, 0, 1920, 10], fill=accent)
        draw.rectangle([0, 10, 1920, 96], fill=CARD)
        draw.line([(0, 96), (1920, 96)], fill=BORDER, width=2)

        draw_rounded(draw, [56, 24, 156, 80], 12, accent)
        draw_text_center(draw, 106, 33, sport_badge, fnt(30), (255, 255, 255))
        draw.text((176, 32), f"GAME {i+1}/{len(games)}  ·  {g['time']} KST", font=fnt(32), fill=NAVY)
        draw_rounded(draw, [760, 22, 1864, 82], 16, AMBER_BG, outline=AMBER_BD, width=2)
        draw_text_center(draw, 1312, 34, g["alert"], fnt(30), AMBER_TX)

        draw_rounded(draw, [56, 118, 1864, 306], 22, CARD, outline=BORDER, width=2)
        paste_logo(img, logos[i][0], 190, 212, 146)
        draw.text((294, 144), g["ko_h"], font=fnt(60), fill=NAVY)
        draw.text((294, 228), f"HOME  ·  {g['rec_h']}", font=fnt(30), fill=EMERALD)

        draw_rounded(draw, [880, 148, 1040, 222], 16, NAVY)
        draw_text_center(draw, 960, 160, "VS", fnt(42), (255, 255, 255))
        draw_text_center(draw, 960, 242, g["mid_line"], fnt(28), BLUE)

        paste_logo(img, logos[i][1], 1730, 212, 146)
        draw_text_right(draw, 1626, 144, g["ko_a"], font=fnt(60), fill=NAVY)
        draw_text_right(draw, 1626, 228, f"AWAY  ·  {g['rec_a']}", font=fnt(30), fill=BLUE)

        # Big Prob Bars
        draw_rounded(draw, [56, 328, 1864, 586], 22, CARD, outline=BORDER, width=2)
        for ri, (lbl, pl, pd, pr, col_l, col_r) in enumerate([
            ("시장 기대 승률 (Shin)", g["shin_h"], g.get("shin_d"), g["shin_a"], accent, (59, 130, 246)),
            (f"AI 모델 승률 ({metric_cnt} 지표)", g["mod_h"], g.get("mod_d"), g["mod_a"], EMERALD, BLUE),
        ]):
            by = 396 + ri * 110
            draw.text((102, by - 46), lbl, font=fnt(32), fill=NAVY)
            hdr_txt = f"홈 {pl:.1f}% · 무 {pd:.1f}% · 원정 {pr:.1f}%" if pd is not None else f"홈 {pl:.1f}%  :  원정 {pr:.1f}%"
            draw_text_right(draw, 1818, by - 46, hdr_txt, font=fnt(32), fill=col_l)
            draw_rounded(draw, [102, by, 1818, by + 62], 16, (226, 232, 240))
            tot = max(pl + pr, 1.0)
            lw = max(130, int(1716 * (pl / tot)))
            draw_rounded(draw, [102, by, 102 + lw, by + 62], 16, col_l)
            draw_rounded(draw, [108 + lw, by, 1818, by + 62], 16, col_r)
            draw.text((124, by + 11), f"{pl:.1f}%", font=fnt(34), fill=(255, 255, 255))
            draw_text_right(draw, 1796, by + 11, f"{pr:.1f}%", font=fnt(34), fill=(255, 255, 255))

        # 2 Wide Cards
        draw_rounded(draw, [56, 608, 944, 868], 22, CARD, outline=BORDER, width=2)
        draw.text((92, 632), "핵심 효율 · 경기 지표", font=fnt(32), fill=BLUE)
        draw.line([(92, 682), (908, 682)], fill=BORDER, width=2)
        draw.text((92, 706), g["m1_label"], font=fnt(31, False), fill=SLATE)
        draw_text_right(draw, 908, 704, g["m1_val"], font=fnt(36), fill=EMERALD)
        draw.text((92, 782), g["m2_label"], font=fnt(31, False), fill=SLATE)
        draw_text_right(draw, 908, 780, g["m2_val"], font=fnt(36), fill=NAVY)

        draw_rounded(draw, [976, 608, 1864, 868], 22, AMBER_BG, outline=AMBER_BD, width=2)
        draw.text((1012, 632), "일정 피로도 · 핵심 변수", font=fnt(32), fill=AMBER_TX)
        draw.line([(1012, 682), (1828, 682)], fill=(252, 211, 77), width=2)
        draw.text((1012, 704), g["right_l1"], font=fnt(34), fill=RED)
        draw.text((1012, 780), g["right_l2"], font=fnt(32), fill=NAVY)

        draw_rounded(draw, [56, 890, 1864, 1006], 20, NAVY)
        draw_rounded(draw, [82, 914, 290, 982], 14, accent)
        draw_text_center(draw, 186, 929, "관전 포인트", fnt(30), (255, 255, 255))
        draw.text((318, 926), g["point"], font=fnt(34), fill=(255, 255, 255))

        draw.text((56, 1028), f"apexjudge.com  |  금전 거래·사행성 무관 · 100% 무료 순수 스포츠 데이터", font=fnt(26), fill=SLATE)
        draw_text_right(draw, 1864, 1028, "경기판단 챌린지", font=fnt(26), fill=accent)
        img.save(os.path.join(slide_dir, f"slide_{i+1:02d}.png"))

    # Outro
    img = Image.new("RGB", (1920, 1080), BG)
    draw = ImageDraw.Draw(img)
    draw.rectangle([0, 0, 1920, 14], fill=accent)
    draw_rounded(draw, [640, 86, 1280, 158], 36, NAVY)
    draw_text_center(draw, 960, 102, "APEXJUDGE · 경기판단 챌린지", fnt(36), (255, 255, 255))
    draw_text_center(draw, 960, 210, "데이터로 스포츠를 읽는 가장 빠른 방법", fnt(66), NAVY)
    draw_text_center(draw, 960, 312, f"전체 {metric_cnt} 지표 & 경기 직전 실시간 결장 브리핑 무료 공개", fnt(36), SLATE)
    cards = [
        (f"{metric_cnt} AI 퀀트 지표", "시장 승률 vs AI 모델\n100% 무료 실시간 갱신"),
        ("6축 변수 경보", "일정 피로 · 결장 변수\n이변 가능성 한눈에 체크"),
        ("100% 무료 · 순수 데이터", "금전 거래·사행성 무관\n순수 스포츠 데이터 연구소"),
    ]
    for ci, (ct, cdesc) in enumerate(cards):
        cx1 = 96 + ci * 590
        draw_rounded(draw, [cx1, 412, cx1 + 548, 682], 24, CARD, outline=BORDER, width=2)
        draw_text_center(draw, cx1 + 274, 456, ct, fnt(40), accent if ci == 0 else (BLUE if ci == 1 else EMERALD))
        for li, ln in enumerate(cdesc.split("\n")):
            draw_text_center(draw, cx1 + 274, 536 + li * 56, ln, fnt(32), NAVY)

    draw_rounded(draw, [320, 748, 1600, 916], 26, NAVY)
    draw_text_center(draw, 960, 774, "고정 댓글 링크 바로가기  →  apexjudge.com", fnt(52), (255, 255, 255))
    draw_text_center(draw, 960, 850, "금전 거래·사행성 무관 · 100% 무료 순수 스포츠 데이터 분석 사이트", fnt(30), (253, 186, 116))
    img.save(os.path.join(slide_dir, "slide_99_outro.png"))

    # White Research Report Thumbnail (1280x720)
    th = Image.new("RGB", (1280, 720), BG)
    td = ImageDraw.Draw(th)
    td.rectangle([0, 0, 1280, 112], fill=NAVY)
    td.rectangle([0, 112, 1280, 120], fill=accent)
    draw_rounded(td, [28, 22, 248, 90], 12, accent)
    draw_text_center(td, 138, 35, date_label[5:], fnt(36), (255, 255, 255))
    td.text((274, 27), f"{sport_kr} 핵심 {len(games)}경기 AI 데이터 리포트", font=fnt(44), fill=(255, 255, 255))
    draw_rounded(td, [985, 24, 1252, 88], 12, (255, 255, 255))
    draw_text_center(td, 1118, 37, "경기판단 챌린지", fnt(29), NAVY)

    for i, g in enumerate(games):
        y = 138 + i * 106
        draw_rounded(td, [34, y + 3, 1250, y + 97], 14, (226, 232, 240))
        draw_rounded(td, [32, y, 1248, y + 94], 14, CARD, outline=BORDER, width=2)
        draw_rounded(td, [50, y + 20, 174, y + 74], 10, accent_bg, outline=accent_bd, width=2)
        draw_text_center(td, 112, y + 30, g["time"], fnt(30), accent)
        paste_logo(th, logos[i][0], 234, y + 47, 72)
        td.text((284, y + 23), g["ko_h"], font=fnt(36), fill=NAVY)
        draw_rounded(td, [548, y + 25, 620, y + 69], 10, NAVY)
        draw_text_center(td, 584, y + 31, "VS", fnt(26), (255, 255, 255))
        paste_logo(th, logos[i][1], 680, y + 47, 72)
        td.text((730, y + 23), g["ko_a"], font=fnt(36), fill=NAVY)
        if g["hot"]:
            draw_rounded(td, [962, y + 18, 1226, y + 76], 12, RED)
            draw_text_center(td, 1094, y + 30, g["tag"], fnt(24), (255, 255, 255))
        else:
            draw_rounded(td, [962, y + 18, 1226, y + 76], 12, BLUE_BG, outline=(147, 197, 253), width=2)
            draw_text_center(td, 1094, y + 30, g["tag"], fnt(24), BLUE)

    td.rectangle([0, 672, 1280, 720], fill=CARD)
    td.line([(0, 672), (1280, 672)], fill=BORDER, width=2)
    draw_text_center(td, 640, 682, f"{metric_cnt} AI 퀀트 지표 · 6축 변수 경보 · 실시간 결장 브리핑 무료 공개  |  apexjudge.com", fnt(21), SLATE)
    thumb_path = os.path.join(out_dir, f"apexjudge_{sport}_{date_label}_thumb.png")
    th.save(thumb_path)
    return date_label, thumb_path


def _synth_gemini_tts(text, out_mp3, api_key, voice_name="Charon"):
    url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash-preview-tts:generateContent?key={api_key}"
    payload = {
        "contents": [{
            "parts": [{
                "text": "차분하고 신뢰감 있는 한국어 스포츠 데이터 아나운서 톤으로 또렷하게 읽어주세요: " + text
            }]
        }],
        "generationConfig": {
            "responseModalities": ["AUDIO"],
            "speechConfig": {
                "voiceConfig": {
                    "prebuiltVoiceConfig": {"voiceName": voice_name}
                }
            }
        }
    }
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json", "User-Agent": UA},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=60) as resp:
        res = json.loads(resp.read().decode("utf-8"))
    parts = res["candidates"][0]["content"]["parts"]
    audio_b64 = next(p["inlineData"]["data"] for p in parts if "inlineData" in p)
    pcm_bytes = base64.b64decode(audio_b64)
    tmp_wav = out_mp3 + ".wav"
    with wave.open(tmp_wav, "wb") as wf:
        wf.setnchannels(1)
        wf.setsampwidth(2)
        wf.setframerate(24000)
        wf.writeframes(pcm_bytes)
    subprocess.run([
        "ffmpeg", "-y", "-loglevel", "error", "-i", tmp_wav,
        "-af", "loudnorm=I=-16:TP=-1.5:LRA=11",
        "-c:a", "libmp3lame", "-b:a", "192k", "-ar", "44100", "-ac", "2", out_mp3
    ], check=True)
    os.remove(tmp_wav)


async def synth_tts(text, out_mp3, voice="ko-KR-HyunsuMultilingualNeural", rate="+2%"):
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if api_key:
        try:
            _synth_gemini_tts(text, out_mp3, api_key, voice_name="Charon")
            return
        except Exception as e:
            print(f"[Gemini TTS fallback -> edge-tts] {e}")
    if edge_tts is None:
        raise RuntimeError("edge-tts가 설치되지 않았습니다. `pip install edge-tts` 후 다시 실행하세요.")
    comm = edge_tts.Communicate(text, voice=voice, rate=rate)
    await comm.save(out_mp3)


def get_dur(audio_path):
    r = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", audio_path],
        capture_output=True, text=True, check=True,
    )
    return float(r.stdout.strip())


async def build_video(sport, max_games, out_root):
    out_root = os.path.abspath(out_root)
    os.makedirs(out_root, exist_ok=True)
    work = os.path.join(out_root, "_work")
    slide_dir, logo_dir, audio_dir, clip_dir = [os.path.join(work, d) for d in ("slides", "logos", "audio", "clips")]
    for d in (slide_dir, logo_dir, audio_dir, clip_dir):
        os.makedirs(d, exist_ok=True)

    raw = fetch_json(API_URLS[sport])
    selected = select_upcoming_games(raw, sport, max_games=max_games)
    if not selected:
        print("예정된 경기가 없습니다.")
        return

    games = [normalize_game(m, sport) for m in selected]
    date_label, thumb_path = render_all_graphics(games, sport, out_root, slide_dir, logo_dir)
    sport_kr = "NBA" if sport == "nba" else "유럽 축구"
    metric_cnt = "열여섯 가지" if sport == "nba" else "열여덟 가지"

    script_dir = os.path.dirname(os.path.abspath(__file__))
    dev_intro_path = os.path.join(script_dir, "dev_intro.mp3")
    has_dev_intro = os.path.exists(dev_intro_path)

    segments = []
    if has_dev_intro:
        segments.append(("slide_00_dev.png", dev_intro_path, None))
        intro_tts = f"{format_date_ko(date_label)} 펼쳐질 {tts_clean(sport_kr)} 주요 {COUNTS_KO.get(len(games), len(games))} 경기를 {metric_cnt} AI 퀀트 지표와 6축 변수 경보로 바로 짚어드리겠습니다."
    else:
        intro_tts = f"안녕하세요, 데이터로 스포츠를 읽는 경기판단 챌린지입니다. {format_date_ko(date_label)} 펼쳐질 {tts_clean(sport_kr)} 주요 {COUNTS_KO.get(len(games), len(games))} 경기를 {metric_cnt} AI 퀀트 지표와 6축 변수 경보로 빠르게 짚어드립니다."
    segments.append(("slide_00_intro.png", "seg_00.mp3", intro_tts))
    for i, g in enumerate(games):
        segments.append((f"slide_{i+1:02d}.png", f"seg_{i+1:02d}.mp3", f"{ORDINALS_KO[i] if i < len(ORDINALS_KO) else str(i+1) + '번째'} 경기, " + g["script"]))
    segments.append((
        "slide_99_outro.png", "seg_99.mp3",
        "오늘 분석한 경기의 전체 AI 퀀트 지표와 실시간 결장 브리핑은 경기판단 챌린지 웹사이트에서 확인하실 수 있습니다. 경기판단 챌린지는 금전 거래나 사행성과 전혀 무관한, 백 퍼센트 무료 순수 AI 스포츠 데이터 분석 사이트입니다. 고정 댓글 링크에서 직접 확인해 보세요. 감사합니다."
    ))

    for _, mp3_name, text in segments:
        if text is not None:
            await synth_tts(text, os.path.join(audio_dir, mp3_name))

    concat_txt = os.path.join(clip_dir, "concat.txt")
    chapters = []
    cur_t = 0.0
    with open(concat_txt, "w", encoding="utf-8") as cf:
        for idx, (img_name, mp3_name, _) in enumerate(segments):
            img_p = os.path.join(slide_dir, img_name)
            aud_p = mp3_name if os.path.isabs(mp3_name) else os.path.join(audio_dir, mp3_name)
            dur = get_dur(aud_p)
            clip_dur = dur + 0.7
            mm, ss = divmod(int(round(cur_t)), 60)
            if has_dev_intro and idx == 0:
                label = "개발자 오프닝 안내"
            elif (has_dev_intro and idx == 1) or (not has_dev_intro and idx == 0):
                label = "핵심 대진 한눈에 보기"
            elif idx == len(segments) - 1:
                label = "마무리 & 무료 데이터 안내"
            else:
                g_idx = idx - (2 if has_dev_intro else 1)
                label = f"{games[g_idx]['ko_h']} vs {games[g_idx]['ko_a']}" 
            chapters.append(f"{mm:02d}:{ss:02d} {label}")
            cur_t += clip_dur

            clip_p = os.path.join(clip_dir, f"clip_{idx:02d}.mp4")
            fo = max(0.0, clip_dur - 0.35)
            subprocess.run([
                "ffmpeg", "-y", "-loglevel", "error",
                "-loop", "1", "-framerate", "30", "-t", f"{clip_dur:.3f}", "-i", img_p,
                "-i", aud_p,
                "-vf", f"scale=1920:1080,fade=t=in:st=0:d=0.35,fade=t=out:st={fo:.2f}:d=0.35,format=yuv420p",
                "-af", "apad=pad_dur=0.7",
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "22", "-r", "30",
                "-c:a", "aac", "-b:a", "192k", "-ar", "44100", "-ac", "2",
                "-t", f"{clip_dur:.3f}", clip_p,
            ], check=True)
            cf.write(f"file '{os.path.abspath(clip_p)}'\n")

    out_mp4 = os.path.join(out_root, f"apexjudge_{sport}_{date_label}.mp4")
    subprocess.run([
        "ffmpeg", "-y", "-loglevel", "error",
        "-f", "concat", "-safe", "0", "-i", concat_txt,
        "-c", "copy", "-movflags", "+faststart", out_mp4,
    ], check=True)

    match_headline = " · ".join(f"{g['ko_h']}-{g['ko_a']}" for g in games[:2])
    upload_txt = os.path.join(out_root, f"apexjudge_{sport}_{date_label}_youtube_upload.txt")
    with open(upload_txt, "w", encoding="utf-8") as uf:
        uf.write(f"[유튜브 제목]\n{date_label[5:]} {sport_kr} {match_headline} 등 핵심 {len(games)}경기 AI 데이터 리포트 | 경기판단 챌린지\n\n")
        uf.write("[유튜브 설명란 (그대로 복사 붙여넣기)]\n")
        uf.write(f"데이터로 스포츠를 읽는 경기판단 챌린지(ApexJudge)입니다.\n")
        uf.write(f"{date_label} {sport_kr} 주요 {COUNTS_KO.get(len(games), len(games))} 경기를 AI 퀀트 지표와 6축 변수 경보로 정리했습니다.\n\n")
        uf.write("▶ 무료 전체 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write("▶ 100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터 연구소\n")
        uf.write("▶ 네이버 블로그(The라운드): https://blog.naver.com/apexjudge\n\n")
        uf.write("[타임라인]\n" + "\n".join(chapters) + "\n\n")
        uf.write("※ 본 영상은 스포츠 경기 데이터 분석 및 관전 정보 제공을 목적으로 합니다.\n")
        uf.write(f"#{sport_kr.replace(' ', '')} #스포츠데이터 #AI분석 #경기판단챌린지 #ApexJudge\n\n")
        uf.write("[고정 댓글]\n")
        uf.write("오늘 다룬 경기들의 전체 AI 퀀트 지표와 실시간 부상·결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")
        uf.write("※ 경기판단 챌린지는 금전 거래나 사행성과 전혀 무관한 100% 무료 순수 AI 스포츠 데이터 분석 사이트입니다.\n")

    print("완료!", out_mp4, thumb_path, upload_txt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sport", choices=["nba", "soccer"], default="nba")
    ap.add_argument("--max-games", type=int, default=5)
    ap.add_argument("--out-dir", default="yt_output")
    args = ap.parse_args()
    asyncio.run(build_video(args.sport, args.max_games, args.out_dir))


if __name__ == "__main__":
    main()
