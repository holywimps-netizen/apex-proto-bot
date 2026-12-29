#!/usr/bin/env python3
"""
ApexJudge (경기판단 챌린지) 주간 유튜브 자동 영상 생성기 v2.0
- 고대비 다크 스포츠 방송 썸네일 (1~5경기 반응형 자동 꽉 참 레이아웃 + 호기심 훅 배너)
- 축구: 최근 5경기 실전 3대 지표(5G 유효슈팅 · 5G 기대득실 · 5G 실제승점 vs 기대승점 거품/불운 판정) 메인 강조
- NBA: 18대 지표 슈팅 공수 매치업(eFG%·3P% vs OPP eFG%·OPP 3P% + 30팀 리그 순위) 메인 강조
- 단조로운 승률 6개 낭독 폐지 -> 경기당 핵심 3문장(결론 훅 · 최근 5G/순위 스토리 · 경기별 진짜 변수)
- 네이버 블로그식 호기심 유발 유튜브 제목 자동 생성 (+ 대안 제목 2종 동봉)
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


def _has_jongseong(w):
    if not w:
        return False
    c = w[-1]
    if "가" <= c <= "힣":
        return (ord(c) - 0xAC00) % 28 != 0
    return False


def eun_neun(w):
    return w + ("은" if _has_jongseong(w) else "는")


def i_ga(w):
    return w + ("이" if _has_jongseong(w) else "가")



def i_ga(word):
    return f"{word}이" if has_batchim(word) else f"{word}가"


def eun_neun(word):
    return f"{word}은" if has_batchim(word) else f"{word}는"


def tts_clean(text):
    t = str(text or "")
    t = re.sub(r"\bUtd\b", "유나이티드", t, flags=re.I)
    t = re.sub(r"\bFC\b", "", t, flags=re.I)
    t = t.replace("18대 핵심 지표", "열여덟 개 핵심 지표").replace("18대 AI 퀀트 지표", "열여덟 개 에이아이 퀀트 지표")
    t = t.replace("18대 지표", "열여덟 개 핵심 지표").replace("18대", "열여덟 개")
    t = t.replace("리그 30팀 순위", "리그 전체 삼십 개 팀 순위").replace("30팀 리그 순위", "삼십 개 팀 리그 순위")
    t = t.replace("30팀 순효율 순위", "삼십 개 팀 순효율 순위").replace("30팀 순위", "삼십 개 팀 순위").replace("30팀", "삼십 개 팀")
    t = t.replace("NBA", "엔비에이").replace("EPL", "이피엘").replace("UCL", "챔피언스리그")
    t = t.replace("xG", "기대득점").replace("xPTS", "기대승점").replace("PSxG", "골키퍼 선방 마진")
    t = t.replace("eFG%", "실효 야투율").replace("3P%", "3점 성공률").replace("OPP", "상대 허용")
    t = t.replace("%p", "퍼센트포인트").replace("%", "퍼센트")
    # Gemini TTS가 100.5를 "백오점오", 100.8을 "백팔점팔"로 잘못 읽는 현상 원천 차단
    _d_map = {"0": "영", "1": "일", "2": "이", "3": "삼", "4": "사", "5": "오", "6": "육", "7": "칠", "8": "팔", "9": "구"}
    t = re.sub(r"(?<!\d)100\.(\d)(?!\d)", lambda m: f"백 점 {_d_map[m.group(1)]}", t)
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


def fetch_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (compatible; ApexJudgeYT/2.0)"})
    with urllib.request.urlopen(req, timeout=25) as r:
        return json.loads(r.read().decode("utf-8"))


def get_logo(url, cache_dir, key):
    if not url:
        return None
    import hashlib
    h = hashlib.md5(f"{key}|{url}".encode("utf-8")).hexdigest()[:12]
    p = os.path.join(cache_dir, f"{re.sub(r'[^a-zA-Z0-9_-]', '_', str(key))}_{h}.png")
    if not os.path.exists(p):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urllib.request.urlopen(req, timeout=8) as r:
                img = Image.open(BytesIO(r.read())).convert("RGBA")
                img.save(p)
        except Exception:
            return None
    try:
        return Image.open(p).convert("RGBA")
    except Exception:
        return None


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


def select_upcoming_games(raw, sport, max_games=5):
    matches = raw if isinstance(raw, list) else raw.get("matches", [])
    now_ms = int(datetime.now(timezone.utc).timestamp() * 1000)
    if sport == "nba":
        upcoming = [m for m in matches if (m.get("utcMs") or 0) > now_ms and not m.get("score_raw")]
        upcoming.sort(key=lambda x: x.get("utcMs", 0))
        if not upcoming:
            return []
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
            return abs(shin - mod) * 2.0 + min(inj, 8)
        if max_games and max_games > 0:
            selected = sorted(pool, key=interest_score, reverse=True)[:max_games]
        else:
            selected = list(pool)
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
        first_ms = upcoming[0]["_utcMs"]
        pool = [m for m in upcoming if m["_utcMs"] - first_ms <= 18 * 3600 * 1000]  # v4.1: 하루 경기 단위(주중 새벽 분리 + 주말 토밤~일새벽 묶음)
        big5 = ("Premier League", "La Liga", "Bundesliga", "Serie A", "Ligue 1", "UCL", "Champions")
        def score_match(m):
            lg = str(m.get("league", ""))
            is_big = 2 if any(k.lower() in lg.lower() for k in big5) else 0
            r5 = (m.get("metrics") or {}).get("recent_5g") or m.get("recent_5g") or {}
            has_r5 = 1 if (isinstance(r5, dict) and r5.get("home") and r5.get("away")) else 0
            vol = m.get("volatility_alert") or {}
            has_vol = 1 if (isinstance(vol, dict) and vol.get("badge_label_ko")) else 0
            return (-is_big, -has_r5, -has_vol, m.get("_utcMs", 0))
        pool.sort(key=score_match)
        selected = pool[:max_games] if (max_games and max_games > 0) else list(pool)
        selected.sort(key=lambda x: x["_utcMs"])
        return selected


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
        fav_diff = round(fav_mod - fav_shin, 1)

        # 핵심 훅 배지 & 썸네일 태그
        if gap >= 6.0:
            hook_badge = f"▲ 시장-AI {gap:.1f}%p 시각 차"
            thumb_tag = f"AI {gap:.0f}%p 괴리"
            tag_bg, tag_fg = RED_BG, ROSE
            priority = 90 + gap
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

        # 5문장 심층 스토리 나레이션 (18대 지표 · 30팀 순위 · 경기 고유 변수 · 중복 표현 제거)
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

        # 문장 2: 유효 야투율(eFG%) 공수 밸런스 비교 (공격 + 상대 슈팅 허용 수비 종합 판단)
        if efg_h and efg_a and opp_efg_h and opp_efg_a:
            efg_diff = efg_h - efg_a          # 양수면 홈 공격 우위
            def_diff = opp_efg_a - opp_efg_h  # 양수면 홈 수비(허용률 낮음) 우위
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
            s2 = f"두 팀의 시즌 공격 효율과 수비 억지력을 비교하면 페인트존 마무리와 야투 성공률에서 승부처가 갈립니다."

        # 문장 3: 3점 화력 vs 외곽 수비 30팀 순위 충돌 (실제 순위 격차·상성별 맞춤 해설)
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
            s3 = f"외곽 슈팅과 리바운드 단속에서 먼저 리듬을 잡는 팀이 3쿼터 이후 주도권을 쥘 가능성이 높습니다."

        # 문장 4: 순효율 마진 & 경기 속도·총점 양상 (체급 차·템포 충돌·화력전 구분)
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

            if pace_diff >= 2.5 and ((rk_pace_h and rk_pace_h <= 5) or (rk_pace_a and rk_pace_a <= 5)):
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

        # 문장 5: 경기 고유 변수 마무리 (중복 0% 보장)
        nba_closers = []
        if fat:
            nba_closers.append((f"nba_fat_{idx}", f"무엇보다 {tts_clean(fat_str)} 강행군이 걸려 있어 4쿼터 후반 체력 저하와 수비 집중력 흔들림을 반드시 체크해야 합니다."))
        if len(inj_h) + len(inj_a) >= 3:
            nba_closers.append((f"nba_inj_{idx}", f"홈 {len(inj_h)}명, 원정 {len(inj_a)}명의 결장 변수가 적지 않은 만큼 경기 직전 최종 선발 라인업과 로테이션 확인이 필수입니다."))
        if gap >= 5.0:
            nba_closers.append(("nba_gap", f"시장과 AI의 시각 차가 {gap:.1f}퍼센트포인트나 벌어져 있는 만큼, 초반 1쿼터 야투 감각이 어느 쪽으로 기우는지 주목해 보세요."))
        nba_fb = [
            ("nba_fb0", f"양 팀 일정 부담이 크지 않아 시즌 슈팅 효율과 외곽 수비 지표가 정직하게 반영될 가능성이 높은 경기입니다."),
            ("nba_fb1", f"벤치 구간 득점력과 후반 클러치 타임 턴오버 관리가 {wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}의 희비를 가를 핵심 변수입니다."),
            ("nba_fb2", f"전반전 페이스 싸움에서 원하는 템포를 먼저 끌어내는 팀이 후반 승부처에서도 유리한 고지를 점할 전망입니다."),
            ("nba_fb3", f"결장 변수보다 코트 위 외곽 슛 컨디션과 수비 리바운드 장악력이 오늘 경기 승패의 결정적 열쇠가 될 것입니다."),
            ("nba_fb4", f"30팀 순위상 드러난 공수 상성이 실전에서도 그대로 이어질지, 초반 외곽 수비 대응을 눈여겨보시기 바랍니다."),
        ]
        nba_closers.extend(nba_fb[idx % len(nba_fb):] + nba_fb[:idx % len(nba_fb)])
        s5 = _pick_unique_closer(nba_closers, used_closers)

        def fmt_rk(val, suffix, rk):
            if val is None:
                return "-"
            r_txt = f" ({rk}위)" if rk else ""
            return f"{val:.1f}{suffix}{r_txt}"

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
                "badge": f"총점 {m.get('total_line', '-')}",
                "badge_bg": EMERALD_BG, "badge_fg": EMERALD,
            },
        ]

        return {
            "sport": "nba",
            "ko_h": ko_h, "ko_a": ko_a, "time": hhmm, "date_full": t_str.split(" ")[0],
            "league": "NBA",
            "logo_h": m.get("logo_h"), "logo_a": m.get("logo_a"),
            "rec_h": m.get("stand_h", ""), "rec_a": m.get("stand_a", ""),
            "shin_h": shin_h, "shin_a": shin_a, "mod_h": mod_h, "mod_a": mod_a,
            "mid_line": f"예상 {m.get('proj_h', '-')} : {m.get('proj_a', '-')} · 총점 {m.get('total_line', '-')}",
            "hook_badge": hook_badge,
            "thumb_tag": thumb_tag, "tag_bg": tag_bg, "tag_fg": WHITE, "tag_border": locals().get("tag_border", tag_fg),
            "hero_title": "18대 지표 핵심 매치업 · 30팀 리그 순위",
            "hero_cards": hero_cards,
            "risk_chips": [fat_str, f"결장 홈 {len(inj_h)} · 원정 {len(inj_a)}", f"시장-AI {gap:.1f}%p 차"],
            "gap": gap, "fav_name": fav_name, "fav_shin": fav_shin, "fav_mod": fav_mod,
            "story_priority": priority,
            "story_type": "gap" if gap >= 6.0 else ("fatigue" if fat else "rank"),
        "script_a": s1,
        "script_b": " ".join([x for x in [s2, s3, s4, s5] if x]),
        "script": f"{s1} {s2} {s3} {s4} {s5}",
        }

    # ==================== SOCCER (최근 5경기 3대 실전 지표 중심!) ====================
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

    # 가장 큰 승률 괴리 방향 계산 (홈/원정 기준)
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

    # 최근 5경기 3대 실전 지표 파싱 (실제 API 키 sot_for/sot_against + sot/sota + raw 폴백 완비)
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
    r5_story_tts = ""
    r5_luck_closer = None
    r5_sot_closer = None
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

        # 최근 5G 핵심 스토리 문장 생성 (문장 2: 최근 5경기 유효슈팅 & 기대득실 중심!)
        sot_dom_val = sot_h if sot_win_team == ko_h else sot_a
        sota_dom_val = sota_h if sot_win_team == ko_h else sota_a
        xg_dom_val = xg5_h if xg_win_team == ko_h else xg5_a
        xga_dom_val = xga5_h if xg_win_team == ko_h else xga5_a

        if abs(sot_net_h - sot_net_a) >= 1.8:
            r5_story_tts = (
                f"최근 5경기 유효슈팅을 보면 {i_ga(tts_clean(sot_win_team))} 경기당 {sot_dom_val:.1f}개 공격에 "
                f"허용은 {sota_dom_val:.1f}개로 슈팅 장악력이 크게 앞서고, 기대득실도 {xg_dom_val:.2f} 대 {xga_dom_val:.2f}로 우세합니다."
            )
            r5_sot_closer = (
                f"최근 5경기 슈팅 순마진에서 {i_ga(tts_clean(sot_win_team))} 확실히 앞서고 있어, "
                f"선제골만 터지면 경기 주도권을 끝까지 쥘 가능성이 높습니다."
            )
        elif abs(xg_net_h - xg_net_a) >= 0.55:
            r5_story_tts = (
                f"최근 5경기 기대득실을 비교하면 {i_ga(tts_clean(xg_win_team))} 경기당 {xg_dom_val:.2f}득점에 "
                f"실점 억제 {xga_dom_val:.2f}골로 내용 면에서 확실한 우위를 쌓아가고 있습니다."
            )
        else:
            r5_story_tts = (
                f"최근 5경기 유효슈팅은 {tts_clean(ko_h)} {sot_h:.1f}개 대 {tts_clean(ko_a)} {sot_a:.1f}개, "
                f"기대득점은 {xg5_h:.2f} 대 {xg5_a:.2f}로 최근 실전 경기력이 팽팽하게 맞서고 있습니다."
            )

        # 운/거품 판별 (문장 3용 강렬한 마무리 + 썸네일 태그)
        if diff_h <= -1.8:
            r5_story_short = f"{ko_h} 5G 불운·반등"
            r5_chip = f"5G {ko_h} 불운·반등 ({diff_h:+.1f}점)"
            r5_luck_closer = (
                f"특히 {eun_neun(tts_clean(ko_h))} 최근 5경기 실제 승점이 {pts_h:.0f}점인데 기대승점은 {xpts_h:.1f}점으로 "
                f"내용 대비 운이 크게 따르지 않았던 만큼, 오늘 경기 반등 여부가 최대 관전 포인트입니다."
            )
            r5_priority = 94
        elif diff_a <= -1.8:
            r5_story_short = f"{ko_a} 5G 불운·반등"
            r5_chip = f"5G {ko_a} 불운·반등 ({diff_a:+.1f}점)"
            r5_luck_closer = (
                f"특히 {eun_neun(tts_clean(ko_a))} 최근 5경기 실제 승점 {pts_a:.0f}점에 비해 기대승점이 {xpts_a:.1f}점으로 "
                f"전형적인 불운 구간에 걸려 있어, 오늘 경기에서 화력이 터질지 주목해야 합니다."
            )
            r5_priority = 94
        elif diff_h >= 1.8:
            r5_story_short = f"{ko_h} 5G 거품 주의"
            r5_chip = f"5G {ko_h} 거품 주의 ({diff_h:+.1f}점)"
            r5_luck_closer = (
                f"반면 {eun_neun(tts_clean(ko_h))} 최근 5경기 실제 승점 {pts_h:.0f}점을 챙겼지만 기대승점은 {xpts_h:.1f}점에 그쳐 "
                f"거품 주의 구간인 만큼, 오늘 경기에서 진짜 실력이 시험대에 오릅니다."
            )
            r5_priority = 92
        elif diff_a >= 1.8:
            r5_story_short = f"{ko_a} 5G 거품 주의"
            r5_chip = f"5G {ko_a} 거품 주의 ({diff_a:+.1f}점)"
            r5_luck_closer = (
                f"반면 {eun_neun(tts_clean(ko_a))} 최근 5경기 실제 승점이 {pts_a:.0f}점이지만 기대승점은 {xpts_a:.1f}점에 불과해 "
                f"과열 거품이 빠질 수 있는 타이밍인지 꼭 짚고 넘어가야 합니다."
            )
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
        # 최근 5G 데이터가 없는 컵대회 등일 때도 밋밋한 휴식 시간 대신 골키퍼 선방 & 역습 상성 배치
        ps_h_f = _safe_float(psxg_obj.get("home"), 0.0)
        ps_a_f = _safe_float(psxg_obj.get("away"), 0.0)
        r5_story_short = f"AI {gap:.1f}%p 괴리" if gap >= 4.0 else f"예상 xG {exp_xg.get('home', '-')}:{exp_xg.get('away', '-')}"
        r5_story_tts = f"오늘 AI 예상 기대득점은 {exp_xg.get('home', 0)} 대 {exp_xg.get('away', 0)}로, 시즌 평균 공격 효율과 전방 압박 강도 차이가 그대로 반영됐습니다."
        r5_chip = f"압박 PPDA {ppda_obj.get('home', '-')} vs {ppda_obj.get('away', '-')}"
        hero_title = "핵심 18대 지표 · 찬스 창출 & 수비·골키퍼 상성"
        hero_cards = [
            {
                "title": "오늘 AI 예상 xG",
                "h_val": f"{exp_xg.get('home', '-')}골",
                "a_val": f"{exp_xg.get('away', '-')}골",
                "badge": f"2.5오버 {over25}%",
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

    # 상단 훅 배지 & 썸네일 태그 결정
    # 일방적 강팀(시장 65%+ 이고 AI도 25%p+ 우세)은 AI 괴리를 과장 강조하지 않고 최근 5G 포인트를 우선 채택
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

    # ==================== 5문장 심층 스토리 나레이션 (최근 5G 정밀 해부 + 마무리 중복 0%!) ====================
    # 문장 1: 매치업 구도 & 시장 vs AI 시각 차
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

    # 문장 2 & 3 & 4: 최근 5경기 유효슈팅 -> 최근 5경기 기대득실 -> 최근 5경기 승점 vs 기대승점(운/거품 판별)
    if has_r5:
        sot_net_h = sot_h - sota_h
        sot_net_a = sot_a - sota_a
        sot_lead = ko_h if sot_net_h >= sot_net_a else ko_a
        xg_net_h = xg5_h - xga5_h
        xg_net_a = xg5_a - xga5_a
        xg_lead = ko_h if xg_net_h >= xg_net_a else ko_a

        # 문장 2: 최근 5경기 유효슈팅 공격·허용 양 팀 정밀 비교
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

        # 문장 3: 최근 5경기 기대득실(xG/xGA) + 오늘 예상 xG 연결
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

        # 문장 4: 최근 5경기 승점 vs 기대승점 (운/거품 정밀 판별)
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
        # 5G 데이터가 없는 컵대회 등일 때도 3문장(s2, s3, s4) 알차게 구성
        s2 = f"오늘 AI 모델이 계산한 예상 기대득점은 {tts_clean(ko_h)} {exp_xg.get('home', 0)}골 대 {tts_clean(ko_a)} {exp_xg.get('away', 0)}골로 공격 화력 차이가 뚜렷하게 반영됐습니다."
        s3 = f"전방 압박 강도 지표인 PPDA는 {ppda_obj.get('home', '-')} 대 {ppda_obj.get('away', '-')}로, 중원 압박과 빌드업 싸움에서 경기 템포가 갈릴 전망입니다."
        s4 = f"수비 라인 역습 노출 등급은 {tts_clean(ko_h)} {ce_h}, {tts_clean(ko_a)} {ce_a}로 나타나 뒷공간 관리와 전환 수비 완성도가 중요합니다."

    # 문장 5: 경기별 고유 전술·변수 마무리 (used_closers로 같은 영상 내 중복 0%!)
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
        closers.append(("under25", f"AI 모델이 2.5골 언더 흐름을 강하게 점치고 있어, 작은 수비 실수 하나가 승패를 가르는 팽팽한 한 골 싸움이 예상됩니다."))

    fallback_pool = [
        ("fb_0", f"결국 최근 5경기에서 쌓아 올린 슈팅 효율과 찬스 마무리 집중력이 오늘 90분 승부의 향방을 가를 핵심 열쇠입니다."),
        ("fb_1", f"초반 선제골이 어느 쪽에서 먼저 터지느냐에 따라 최근 5경기 흐름이 그대로 굳어질지, 반전이 일어날지 지켜보시기 바랍니다."),
        ("fb_2", f"순위표 이미지보다 최근 5경기 실전 데이터가 훨씬 정직하게 말해주는 경기인 만큼, 전반 슈팅 템포와 점유율 균형을 눈여겨보세요."),
        ("fb_3", f"양 팀의 최근 5경기 공격 전개와 실점 억제력이 정면으로 맞부딪히는 만큼, 세트피스와 세컨드볼 집중력이 승패를 좌우할 전망입니다."),
        ("fb_4", f"데이터상 최근 5경기 실전 폼의 미세한 차이가 후반 승부처 결정력으로 이어질지 확인하는 것이 오늘 경기의 백미입니다."),
    ]
    closers.extend(fallback_pool[idx % len(fallback_pool):] + fallback_pool[:idx % len(fallback_pool)])
    s5 = _pick_unique_closer(closers, used_closers)

    # 우측 핵심 체크 변수 칩 (의미 없는 장시간 휴식 대신 최근 5G 핵심 요약 우선!)
    risk_chips = []
    if vol_badge:
        risk_chips.append(vol_badge)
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

    return {
        "sport": "soccer",
        "ko_h": ko_h, "ko_a": ko_a, "time": raw_t, "date_full": date_full,
        "league": lg,
        "logo_h": m.get("logo_h"), "logo_a": m.get("logo_a"),
        "rec_h": f"Elo {elo_obj.get('home', '-')}", "rec_a": f"Elo {elo_obj.get('away', '-')}",
        "shin_h": shin_h, "shin_d": shin_d, "shin_a": shin_a,
        "mod_h": mod_h, "mod_d": mod_d, "mod_a": mod_a,
        "mid_line": f"예상 xG {exp_xg.get('home', '-')} : {exp_xg.get('away', '-')}",
        "hook_badge": hook_badge,
        "thumb_tag": thumb_tag, "tag_bg": tag_bg, "tag_fg": WHITE, "tag_border": locals().get("tag_border", tag_fg),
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


def generate_curiosity_titles(games, sport, date_label):
    """검색 키워드 우선 배치 + 호기심 훅 결합 유튜브 제목 & 썸네일 문구 생성 (사행성 단어 0%)"""
    top = max(games, key=lambda g: g.get("story_priority", 0))
    n = len(games)
    md = date_label[5:].replace("-", "/")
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
            title_main = f"[{md} {lg_tag}] {top_match}{second_match} | AI가 {top['gap']:.1f}%p 다르게 본 핵심 {n}경기 분석"
        elif top["story_type"] == "luck":
            thumb_hook = f"{top['r5_story_short']}! 최근 5G 내용 반전 체크"
            title_main = f"[{md} {lg_tag}] {top_match}{second_match} | 최근 5경기 내용 반전 AI 데이터 분석"
        else:
            thumb_hook = f"{md} {sport_kr} {n}경기 · 최근 5G 거품·반등 체크"
            title_main = f"[{md} {lg_tag}] {top_match}{second_match} | 최근 5경기 실전 데이터 핵심 {n}경기 분석"

        alt1 = f"[{md} 해외축구] {top_match} 외 {max(n-1, 0)}경기 | 최근 5G 유효슈팅·기대승점 AI 리포트"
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


def _draw_center_mid_shadow(draw, cx, cy, text, font, fill, shadow=(0, 0, 0, 210), offset=(3, 4)):
    bb = draw.textbbox((0, 0), text, font=font)
    tw, th = bb[2] - bb[0], bb[3] - bb[1]
    x = int(cx - tw / 2)
    y = int(cy - th / 2 - bb[1])
    if shadow and shadow[3] > 0:
        draw.text((x + offset[0], y + offset[1]), text, font=font, fill=shadow)
    draw.text((x, y), text, font=font, fill=fill)


def _build_poster_spec(games, sport, date_label):
    """안 A (핵심 1경기 + 초대형 숫자 반전) 포스터용 동적 카피·수치·색상 자동 추출"""
    top = max(games, key=lambda g: g.get("story_priority", 0))
    n = len(games)
    md = date_label[5:].replace("-", "/")
    lg_label = top.get("league", "유럽 축구") if sport == "soccer" else "NBA"
    top_pill = f"{md} {lg_label} 핵심 {n}경기"

    match_strs = [f"{_short_team(g['ko_h'])} vs {_short_team(g['ko_a'])}" for g in games[:3]]
    ticker = "   ·   ".join(match_strs)
    if n > 3:
        ticker += f"   외 {n - 3}경기"

    if sport == "soccer":
        dh = float(top.get("r5_diff_h") or 0.0)
        da = float(top.get("r5_diff_a") or 0.0)
        has_r5 = bool(top.get("has_r5"))

        if has_r5 and (dh <= -1.5 or da <= -1.5):
            is_h = dh <= da
            t_name = _short_team(top["ko_h"] if is_h else top["ko_a"])
            pts = float(top["r5_pts_h"] if is_h else top["r5_pts_a"])
            xpts = float(top["r5_xpts_h"] if is_h else top["r5_xpts_a"])
            sot = float(top["r5_sot_h"] if is_h else top["r5_sot_a"])
            diff = abs(pts - xpts)
            return {
                "top_pill": top_pill, "ticker": ticker, "n": n,
                "head_w": f"{t_name}, ", "head_y": f"승점 {pts:.0f}점의 착시?",
                "l_label": "최근 5경기 실제 승점", "l_val": f"{pts:.0f}점", "l_sub": "순위표만 보면 최악의 부진",
                "r_label": "AI 기대승점 (xPTS)", "r_val": f"{xpts:.1f}점", "r_sub": f"유효슈팅 {sot:.1f}개 · 경기력 최상",
                "mid_top": f"격차 {diff:.1f}점!", "mid_bot": "오늘 반등?",
                "l_theme": "crimson", "r_theme": "emerald",
            }
        elif has_r5 and (dh >= 1.5 or da >= 1.5):
            is_h = dh >= da
            t_name = _short_team(top["ko_h"] if is_h else top["ko_a"])
            pts = float(top["r5_pts_h"] if is_h else top["r5_pts_a"])
            xpts = float(top["r5_xpts_h"] if is_h else top["r5_xpts_a"])
            sota = float(top["r5_sota_h"] if is_h else top["r5_sota_a"])
            diff = abs(pts - xpts)
            return {
                "top_pill": top_pill, "ticker": ticker, "n": n,
                "head_w": f"{t_name}, ", "head_y": f"승점 {pts:.0f}점의 거품?",
                "l_label": "최근 5경기 실제 승점", "l_val": f"{pts:.0f}점", "l_sub": "결과는 잘 나왔지만...",
                "r_label": "AI 기대승점 (xPTS)", "r_val": f"{xpts:.1f}점", "r_sub": f"유효슈팅 허용 {sota:.1f}개 경고",
                "mid_top": f"거품 +{diff:.1f}점!", "mid_bot": "진짜 실력은?",
                "l_theme": "blue", "r_theme": "crimson",
            }
        elif has_r5:
            sh = float(top.get("r5_sot_h") or 0.0)
            sa = float(top.get("r5_sot_a") or 0.0)
            xgh = float(top.get("r5_xg_h") or 0.0)
            xga = float(top.get("r5_xg_a") or 0.0)
            nh, na = _short_team(top["ko_h"]), _short_team(top["ko_a"])
            dom = nh if sh >= sa else na
            return {
                "top_pill": top_pill, "ticker": ticker, "n": n,
                "head_w": f"{nh} vs {na}, ", "head_y": "최근 5G 완전 격차!",
                "l_label": f"{nh} 5G 유효슈팅", "l_val": f"{sh:.1f}개", "l_sub": f"최근 5G 기대득점 {xgh:.2f}골",
                "r_label": f"{na} 5G 유효슈팅", "r_val": f"{sa:.1f}개", "r_sub": f"최근 5G 기대득점 {xga:.2f}골",
                "mid_top": f"차이 {abs(sh - sa):.1f}개!", "mid_bot": f"{dom} 우세?",
                "l_theme": "blue", "r_theme": "emerald",
            }
        else:
            fn = _short_team(top["fav_name"])
            return {
                "top_pill": top_pill, "ticker": ticker, "n": n,
                "head_w": f"{fn} {top['fav_shin']:.0f}%? ", "head_y": "AI 생각은 달랐다!",
                "l_label": "시장 기대 승률", "l_val": f"{top['fav_shin']:.0f}%", "l_sub": f"{fn} 일방적 기대",
                "r_label": "AI 모델 승률", "r_val": f"{top['fav_mod']:.0f}%", "r_sub": "18대 지표 정밀 보정",
                "mid_top": f"{top['gap']:.1f}%p 차!", "mid_bot": "반전 변수?",
                "l_theme": "blue", "r_theme": "emerald",
            }
    else:
        fn = _short_team(top["fav_name"])
        nh, na = _short_team(top["ko_h"]), _short_team(top["ko_a"])
        if top.get("gap", 0) >= 5.0:
            return {
                "top_pill": top_pill, "ticker": ticker, "n": n,
                "head_w": f"{fn} {top['fav_shin']:.0f}%? ", "head_y": "AI는 다르게 봤다!",
                "l_label": "시장 기대 승률", "l_val": f"{top['fav_shin']:.0f}%", "l_sub": f"{nh} vs {na}",
                "r_label": "AI 모델 승률", "r_val": f"{top['fav_mod']:.0f}%", "r_sub": "18대 지표 · 30팀 순위 반영",
                "mid_top": f"{top['gap']:.1f}%p 차!", "mid_bot": "이변 경고?",
                "l_theme": "blue", "r_theme": "amber",
            }
        else:
            return {
                "top_pill": top_pill, "ticker": ticker, "n": n,
                "head_w": f"{nh} vs {na}, ", "head_y": "오늘 최고 빅매치!",
                "l_label": f"{nh} AI 승률", "l_val": f"{top['mod_h']:.0f}%", "l_sub": top.get("rec_h", "홈 경기"),
                "r_label": f"{na} AI 승률", "r_val": f"{top['mod_a']:.0f}%", "r_sub": top.get("rec_a", "원정 경기"),
                "mid_top": "30팀 순위", "mid_bot": "승부처는?",
                "l_theme": "emerald", "r_theme": "amber",
            }


# ==================== v4.0 LIGHT EDITORIAL & 1.0s MOTION GRAPHIC ENGINE ====================
from PIL import ImageFilter

LT_BG         = (242, 247, 250)  # Cool airy off-white matching isometric illustrations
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
    p = _asset_path("BlackHanSans-Regular.ttf")
    if p:
        try:
            return ImageFont.truetype(p, size)
        except Exception:
            pass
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

def _draw_progress_bar(d, w, current_idx, total, accent):
    margin, gap = 64, 8
    total = max(1, total)
    bar_w = max(8, (w - margin * 2 - gap * (total - 1)) // total)
    for i in range(total):
        x0 = margin + i * (bar_w + gap)
        d.rounded_rectangle((x0, 20, x0 + bar_w, 28), radius=4, fill=accent if i < current_idx else (216, 224, 236))

def _select_thumb_games(games):
    if len(games) <= 5:
        return list(games)
    hero = max(games, key=lambda x: abs(x.get("gap", 0)))
    top5 = list(games[:5])
    if hero not in top5:
        top5[-1] = hero
    return top5

def render_thumbnail_v2(games, sport, date_label, thumb_hook, out_path, logo_dir):
    """v4.0 Branded Thumbnail: NBA=Court+Hoops, Soccer=AJ Green Turf, BlackHanSans two-tone impact title, top 5 games."""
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
        part1 = "유럽 축구 전 경기 "
        part2 = "AI 데이터 분석"

    scrim = Image.new("RGBA", (TW, TH), (0, 0, 0, 0))
    scd = ImageDraw.Draw(scrim)
    for y in range(215):
        a = int(175 * (1 - y / 215))
        scd.line((0, y, TW, y), fill=scrim_col + (a,))
    th.alpha_composite(scrim)

    # Soccer top-left AJ brand badge
    if not is_nba and _asset_path("icon-512.png"):
        aj_badge = Image.open(_asset_path("icon-512.png")).convert("RGBA").resize((74, 74), Image.LANCZOS)
        mask_b = Image.new("L", (74, 74), 0)
        ImageDraw.Draw(mask_b).rounded_rectangle((0, 0, 74, 74), radius=16, fill=255)
        ImageDraw.Draw(th).rounded_rectangle((28, 20, 110, 102), radius=18, fill=(255, 255, 255, 235))
        th.paste(aj_badge, (32, 24), mask_b)

    td = ImageDraw.Draw(th)
    # Clean single top pill: "{M}월 {D}일 · AI 18대 지표 분석" (no NBA duplication!)
    try:
        m_i, d_i = int(date_label[5:7]), int(date_label[8:10])
        date_md = f"{m_i}월 {d_i}일"
    except Exception:
        date_md = date_label[5:]
    pill_txt = f"{date_md} · AI 18대 지표 분석"
    pf = fnt(30, True)
    pw = _tw(td, pill_txt, pf) + 52
    td.rounded_rectangle((TW // 2 - pw // 2, 16, TW // 2 + pw // 2, 64), radius=24, fill=pill_bg, outline=pill_out, width=3)
    draw_text_center(td, TW // 2, 23, pill_txt, pf, pill_fg)

    # Ultra-bold two-tone BlackHanSans title
    impact_sz = 78 if is_nba else 70
    imp = impact_fnt(impact_sz)
    w1 = _tw(td, part1, imp)
    w2 = _tw(td, part2, imp)
    sx = (TW - (w1 + w2)) // 2
    sy = 78 if is_nba else 82
    td.text((sx + 5, sy + 6), part1, font=imp, fill=(5, 10, 24), stroke_width=8, stroke_fill=(5, 10, 24))
    td.text((sx + w1 + 5, sy + 6), part2, font=imp, fill=(5, 10, 24), stroke_width=8, stroke_fill=(5, 10, 24))
    td.text((sx, sy), part1, font=imp, fill=LT_YELLOW, stroke_width=7, stroke_fill=(12, 20, 42))
    td.text((sx + w1, sy), part2, font=imp, fill=(255, 255, 255), stroke_width=7, stroke_fill=(12, 20, 42))

    # Crisp White Matchup Board (shows top 5 games; leaves side hoops / turf visible!)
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

        glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"])
        gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"])
        l_sz = min(64, max(44, row_h - 22))
        paste_logo(th, glh, bx0 + 82, rcy, l_sz)
        paste_logo(th, gla, bx1 - 82, rcy, l_sz)
        td = ImageDraw.Draw(th)

        nf_h, _ = fit_font(td, g["ko_h"], 300, 42, 26, True)
        nf_a, _ = fit_font(td, g["ko_a"], 300, 42, 26, True)
        draw_text_center(td, bx0 + 295, rcy - 22, g["ko_h"], nf_h, LT_INK)
        draw_text_center(td, bx1 - 295, rcy - 22, g["ko_a"], nf_a, LT_INK)

        vs_bg = LT_ORANGE if g is hero else (LT_BLUE if is_nba else LT_GREEN_DARK)
        td.rounded_rectangle((TW // 2 - 42, rcy - 22, TW // 2 + 42, rcy + 22), radius=13, fill=vs_bg)
        draw_text_center(td, TW // 2, rcy - 17, "VS", fnt(28, True), (255, 255, 255))

    if extra_cnt > 0:
        ftxt = f"+ 외 {extra_cnt}경기 포함 오늘 전 경기({len(games)}경기) 분석 수록"
        ff = fnt(24, True)
        fw = _tw(td, ftxt, ff) + 44
        td.rounded_rectangle((TW // 2 - fw // 2, TH - 50, TW // 2 + fw // 2, TH - 10), radius=20, fill=(15, 23, 42, 235), outline=LT_YELLOW, width=2)
        draw_text_center(td, TW // 2, TH - 44, ftxt, ff, LT_YELLOW)

    th.convert("RGB").save(out_path, quality=95)


def render_dev_slide(games, sport, date_label, thumb_hook, out_path):
    """Bright Light Editorial Developer Intro Slide (v4.0)."""
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG
    sport_kr = "NBA" if is_nba else "유럽 축구"

    im = Image.new("RGBA", (W, H), LT_BG + (255,))
    dd = ImageDraw.Draw(im)
    dd.rectangle((0, 0, W, 12), fill=accent)
    draw_rounded(dd, (670, 130, 1250, 200), 35, accent)
    draw_text_center(dd, W // 2, 146, "APEXJUDGE · 경기판단 챌린지", fnt(32, True), (255, 255, 255))
    draw_text_center(dd, W // 2, 254, f"{date_label[5:]} {sport_kr} 전 경기({len(games)}경기) AI 브리핑", fnt(60, True), LT_INK)
    draw_text_center(dd, W // 2, 344, thumb_hook, fnt(40, True), LT_ORANGE if is_nba else LT_GREEN_DARK)

    _draw_shadow_card(im, (280, 444, 1640, 720), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=24, offset=8)
    dd = ImageDraw.Draw(im)
    draw_rounded(dd, (810, 480, 1110, 526), 23, accent_bg, outline=accent, width=2)
    draw_text_center(dd, W // 2, 488, "개발자 브리핑 안내", fnt(28, True), accent)
    draw_text_center(dd, W // 2, 566, "모든 경기 지표가 AI 데이터로 분석되는 만큼,", fnt(36, True), LT_INK)
    dev_sub = (
        "18대 핵심 지표와 30팀 순위, 결장·일정 변수를 알차게 정리해 드립니다."
        if is_nba else
        "최근 5경기 실전 흐름과 18대 핵심 지표를 알차게 정리해 드립니다."
    )
    draw_text_center(dd, W // 2, 628, dev_sub, fnt(34, False), LT_SUB)

    draw_rounded(dd, (500, 810, 1420, 886), 38, LT_CARD, outline=LT_BORDER, width=2)
    draw_text_center(dd, W // 2, 830, "100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터", fnt(27, True), LT_SUB)
    im.convert("RGB").save(out_path, quality=95)


def render_intro_overview_frame(games, sport, date_label, logo_dir, progress=1.0, illus_cache=None):
    """Animated Bright Editorial Overview Slide with Isometric Data Lab Illustration (supports 1..16+ games)."""
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG
    sport_kr = "NBA" if is_nba else "유럽 축구"

    im = Image.new("RGBA", (W, H), LT_BG + (255,))

    # Right isometric illustration with smooth fade-in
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
    draw_text_center(idw, 247, 87, "경기판단 챌린지 · AI 브리핑", fnt(24, True), accent)

    idw.text((90, 154), f"오늘의 {sport_kr} 전 경기 ({len(games)}경기)", font=fnt(64, True), fill=LT_INK)
    try:
        date_md = f"{int(date_label[5:7])}월 {int(date_label[8:10])}일"
    except Exception:
        date_md = date_label[5:]
    sub_meta = f"{date_md} · 한국 시간 기준 · 18대 지표 30팀 순위" if is_nba else f"{date_md} · 한국 시간 기준 · 최근 5G 실전 지표"
    idw.text((94, 244), sub_meta, font=fnt(28, True), fill=LT_SUB)
    idw.line((90, 296, 1010, 296), fill=LT_BORDER, width=2)

    hero = max(games, key=lambda x: abs(x.get("gap", 0))) if games else None
    n = len(games)
    two_col = (n >= 7)

    for i, g in enumerate(games):
        # Staggered row entrance across progress [0..1]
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
            glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"])
            gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"])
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
            # Compact 2-column grid for 7..16 games on left half
            col = i // ((n + 1) // 2)
            row = i % ((n + 1) // 2)
            row_step = min(84, 620 // max(1, (n + 1) // 2))
            lx = (90 if col == 0 else 560) + dx
            ly = 322 + row * row_step
            rcy = ly + 30
            idw.text((lx, ly + 14), g["time"], font=fnt(22, True), fill=LT_SUB)
            glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"])
            gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"])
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


def render_slide_a_frame(g, idx, total, logo_dir, progress=1.0):
    """Animated Slide A: Dual Floating Team Cards (NO diagonal split!) + animated Market vs AI bars."""
    W, H = 1920, 1080
    is_nba = (g["sport"] == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    im = Image.new("RGBA", (W, H), LT_BG + (255,))
    sd = ImageDraw.Draw(im)

    _draw_progress_bar(sd, W, idx, total, accent=accent)
    draw_rounded(sd, (64, 52, 184, 102), 14, accent)
    draw_text_center(sd, 124, 61, f"{idx} / {total}", fnt(28, True), (255, 255, 255))
    sd.text((204, 60), f"{g['date_full'][5:]} {g['time']}  ·  {g['league']} 매치업 브리핑", font=fnt(29, True), fill=LT_SUB)
    draw_text_right(sd, W - 64, 60, "경기판단 챌린지  ·  apexjudge.com", fnt(26, True), LT_MUTED)

    # Motion Phase 1 (0.0 -> 0.55): Left & Right Floating Team Cards slide in smoothly
    p_cards = _ease_out(min(1.0, progress / 0.55))
    off_l = int((1.0 - p_cards) * -140)
    off_r = int((1.0 - p_cards) * 140)

    card_y0, card_y1 = 148, 632
    left_box  = (100 + off_l, card_y0, W // 2 - 48 + off_l, card_y1)
    right_box = (W // 2 + 48 + off_r, card_y0, W - 100 + off_r, card_y1)

    _draw_shadow_card(im, left_box, 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=24, offset=8)
    _draw_shadow_card(im, right_box, 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=24, offset=8)
    sd = ImageDraw.Draw(im)

    draw_rounded(sd, (left_box[0], card_y0, left_box[2], card_y0 + 18), 9, LT_GREEN)
    draw_rounded(sd, (right_box[0], card_y0, right_box[2], card_y0 + 18), 9, LT_BLUE)

    lh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"])
    la = get_logo(g.get("logo_a"), logo_dir, g["ko_a"])
    lcx = (left_box[0] + left_box[2]) // 2
    rcx = (right_box[0] + right_box[2]) // 2

    draw_rounded(sd, (lcx - 68, card_y0 + 42, lcx + 68, card_y0 + 86), 22, LT_GREEN_BG, outline=LT_GREEN, width=2)
    draw_text_center(sd, lcx, card_y0 + 50, "HOME", fnt(24, True), LT_GREEN)
    paste_logo(im, lh, lcx, card_y0 + 212, 190)
    sd = ImageDraw.Draw(im)
    nf_h, _ = fit_font(sd, g["ko_h"], 660, 66, 36, True)
    draw_text_center(sd, lcx, card_y0 + 328, g["ko_h"], nf_h, LT_INK)
    draw_text_center(sd, lcx, card_y0 + 418, g.get("rec_h", ""), fnt(31, True), LT_SUB)

    draw_rounded(sd, (rcx - 68, card_y0 + 42, rcx + 68, card_y0 + 86), 22, LT_BLUE_BG, outline=LT_BLUE, width=2)
    draw_text_center(sd, rcx, card_y0 + 50, "AWAY", fnt(24, True), LT_BLUE)
    paste_logo(im, la, rcx, card_y0 + 212, 190)
    sd = ImageDraw.Draw(im)
    nf_a, _ = fit_font(sd, g["ko_a"], 660, 66, 36, True)
    draw_text_center(sd, rcx, card_y0 + 328, g["ko_a"], nf_a, LT_INK)
    draw_text_center(sd, rcx, card_y0 + 418, g.get("rec_a", ""), fnt(31, True), LT_SUB)

    # Center VS badge pops in
    p_vs = _ease_out(max(0.0, (progress - 0.18) / 0.35))
    if p_vs > 0.05:
        vr = max(14, int(54 * p_vs))
        vcy = (card_y0 + card_y1) // 2
        draw_rounded(sd, (W // 2 - vr, vcy - vr, W // 2 + vr, vcy + vr), vr, LT_ORANGE, outline=LT_CARD, width=6)
        if p_vs > 0.55:
            draw_text_center(sd, W // 2, vcy - 24, "VS", fnt(42, True), (255, 255, 255))

    # Motion Phase 2 (0.25 -> 1.0): Bottom Market vs AI Probability Card + Animated Fill Bars + Count-up!
    p_bars = _ease_out(max(0.0, (progress - 0.22) / 0.78))
    _draw_shadow_card(im, (100, 674, W - 100, 1000), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=24, offset=8)
    sd = ImageDraw.Draw(im)

    is_big_gap = abs(g.get("gap", 0)) >= 10
    badge_bg = LT_RED_BG if is_big_gap else LT_ORANGE_BG
    badge_fg = LT_RED if is_big_gap else LT_ORANGE
    draw_rounded(sd, (142, 706, 434, 756), 14, badge_bg, outline=badge_fg, width=2)
    draw_text_center(sd, 288, 716, f"시장-AI {abs(g.get('gap', 0)):.1f}%p 시각 차", fnt(25, True), badge_fg)
    summary_txt = f"시장은 {g['fav_name']} {g['fav_shin']:.0f}% 우세, AI 모델은 {g['fav_mod']:.0f}%로 평가"
    sf, _ = fit_font(sd, summary_txt, W - 620, 30, 22, True)
    sd.text((456, 714), summary_txt, font=sf, fill=LT_INK)

    bar_x0, bar_x1 = 356, W - 158
    bar_w = bar_x1 - bar_x0

    def _draw_prob_row(y, label, h_pct, a_pct, h_col, a_col, d_pct=None):
        sd.text((146, y + 6), label, font=fnt(28, True), fill=LT_SUB)
        cur_w = int(bar_w * p_bars)
        draw_rounded(sd, (bar_x0, y, bar_x1, y + 54), 14, (226, 232, 240))
        if cur_w > 24:
            if d_pct is None:
                hw = int(cur_w * (h_pct / 100.0))
                draw_rounded(sd, (bar_x0, y, bar_x0 + cur_w, y + 54), 14, a_col)
                if hw > 24:
                    draw_rounded(sd, (bar_x0, y, bar_x0 + hw, y + 54), 14, h_col)
                    sd.line((bar_x0 + hw, y, bar_x0 + hw, y + 54), fill=LT_CARD, width=4)
                disp_h = h_pct * p_bars
                disp_a = a_pct * p_bars
                sd.text((bar_x0 + 20, y + 10), f"{_short_team(g['ko_h'])} {disp_h:.0f}%", font=fnt(27, True), fill=(255, 255, 255))
                if cur_w > 340:
                    draw_text_right(sd, bar_x0 + cur_w - 20, y + 10, f"{_short_team(g['ko_a'])} {disp_a:.0f}%", font=fnt(27, True), fill=(255, 255, 255))
            else:
                hw = int(cur_w * (h_pct / 100.0))
                dw = int(cur_w * (d_pct / 100.0))
                draw_rounded(sd, (bar_x0, y, bar_x0 + cur_w, y + 54), 14, a_col)
                if hw + dw > 24:
                    draw_rounded(sd, (bar_x0, y, bar_x0 + hw + dw, y + 54), 14, (148, 163, 184))
                if hw > 24:
                    draw_rounded(sd, (bar_x0, y, bar_x0 + hw, y + 54), 14, h_col)
                sd.text((bar_x0 + 18, y + 10), f"홈 {h_pct*p_bars:.0f}%", font=fnt(26, True), fill=(255, 255, 255))
                if cur_w > 460:
                    draw_text_center(sd, bar_x0 + hw + dw // 2, y + 10, f"무 {d_pct*p_bars:.0f}%", fnt(24, True), (255, 255, 255))
                    draw_text_right(sd, bar_x0 + cur_w - 18, y + 10, f"원정 {a_pct*p_bars:.0f}%", fnt(26, True), (255, 255, 255))

    _draw_prob_row(794, "시장 기대 승률", g["shin_h"], g["shin_a"], LT_BLUE, (148, 163, 184), g.get("shin_d"))
    _draw_prob_row(872, "AI 모델 승률", g["mod_h"], g["mod_a"], LT_GREEN, (71, 85, 105), g.get("mod_d"))

    risk_line = "  ·  ".join(g.get("risk_chips", [])[:3])
    draw_text_center(sd, W // 2, 948, f"체크 변수:  {risk_line}", fnt(24, True), LT_SUB)
    return im.convert("RGB")


def render_slide_b_frame(g, idx, total, logo_dir, progress=1.0):
    """Animated Slide B: Airy White 3-Metric Comparison Cards + Bottom Takeaway Strip."""
    W, H = 1920, 1080
    is_nba = (g["sport"] == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    im = Image.new("RGBA", (W, H), LT_BG + (255,))
    bd = ImageDraw.Draw(im)

    _draw_progress_bar(bd, W, idx, total, accent=accent)
    draw_rounded(bd, (64, 52, 184, 102), 14, accent)
    draw_text_center(bd, 124, 61, f"{idx} / {total}", fnt(28, True), (255, 255, 255))

    lh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"])
    la = get_logo(g.get("logo_a"), logo_dir, g["ko_a"])
    paste_logo(im, lh, 224, 77, 44)
    bd = ImageDraw.Draw(im)
    m_txt = f"{g['ko_h']}  vs  {g['ko_a']}"
    bd.text((258, 60), m_txt, font=fnt(31, True), fill=LT_INK)
    paste_logo(im, la, 258 + _tw(bd, m_txt, fnt(31, True)) + 34, 77, 44)
    bd = ImageDraw.Draw(im)
    draw_text_right(bd, W - 64, 62, g.get("hero_title", "18대 AI 핵심 지표"), fnt(25, True), LT_SUB)

    bd.text((80, 124), "핵심 3대 지표 정밀 비교", font=fnt(50, True), fill=LT_INK)
    draw_text_right(bd, W - 80, 142, f"{g['ko_h']}(홈)  vs  {g['ko_a']}(원정)", fnt(29, True), LT_SUB)
    bd.line((80, 196, W - 80, 196), fill=LT_BORDER, width=2)

    cards = g.get("hero_cards", [])[:3]
    cy_start, card_h, card_gap = 220, 206, 24
    acc_cols = [LT_BLUE, LT_ORANGE, LT_GREEN]

    for idx_c, c in enumerate(cards):
        st = idx_c * 0.18
        lp = _ease_out((progress - st) / 0.45)
        if lp <= 0.01:
            continue
        dy = int((1.0 - lp) * 38)
        y0 = cy_start + idx_c * (card_h + card_gap) + dy
        y1 = y0 + card_h

        _draw_shadow_card(im, (80, y0, W - 80, y1), 24, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=18, offset=6)
        bd = ImageDraw.Draw(im)
        draw_rounded(bd, (80, y0 + 22, 92, y1 - 22), 6, acc_cols[idx_c % 3])
        bd.text((124, y0 + 22), c["title"], font=fnt(33, True), fill=LT_INK)

        if c.get("badge"):
            bw = _tw(bd, c["badge"], fnt(24, True)) + 34
            bg_b = LT_ORANGE_BG if idx_c == 1 else LT_BLUE_BG
            fg_b = LT_ORANGE if idx_c == 1 else LT_BLUE
            draw_rounded(bd, (W - 110 - bw, y0 + 22, W - 110, y0 + 62), 14, bg_b)
            draw_text_center(bd, W - 110 - bw // 2, y0 + 28, c["badge"], fnt(24, True), fg_b)

        strip_y0, strip_y1 = y0 + 80, y1 - 22
        mid_x = W // 2
        sub_lbl = c.get("sub_label", ("속도" if (is_nba and idx_c == 2) else ("허용" if is_nba else "")))
        sub_col = LT_CYAN if sub_lbl == "속도" else LT_RED

        # Home strip
        draw_rounded(bd, (124, strip_y0, mid_x - 16, strip_y1), 16, LT_TINT, outline=LT_BORDER, width=1)
        bd.text((150, strip_y0 + 14), f"[홈] {g['ko_h']}", font=fnt(24, True), fill=LT_GREEN)
        vf_h, _ = fit_font(bd, str(c["h_val"]), 360, 39, 24, True)
        bd.text((150, strip_y0 + 48), str(c["h_val"]), font=vf_h, fill=LT_INK)
        if c.get("h_sub"):
            stxt = f"{sub_lbl} {c['h_sub']}" if (sub_lbl and sub_lbl not in str(c["h_sub"])) else str(c["h_sub"])
            sf_h, _ = fit_font(bd, stxt, 340, 34, 22, True)
            draw_text_right(bd, mid_x - 38, strip_y0 + 36, stxt, sf_h, sub_col)

        # Away strip
        draw_rounded(bd, (mid_x + 16, strip_y0, W - 110, strip_y1), 16, LT_TINT, outline=LT_BORDER, width=1)
        bd.text((mid_x + 42, strip_y0 + 14), f"[원정] {g['ko_a']}", font=fnt(24, True), fill=LT_BLUE)
        vf_a, _ = fit_font(bd, str(c["a_val"]), 360, 39, 24, True)
        bd.text((mid_x + 42, strip_y0 + 48), str(c["a_val"]), font=vf_a, fill=LT_INK)
        if c.get("a_sub"):
            stxt = f"{sub_lbl} {c['a_sub']}" if (sub_lbl and sub_lbl not in str(c["a_sub"])) else str(c["a_sub"])
            sf_a, _ = fit_font(bd, stxt, 340, 34, 22, True)
            draw_text_right(bd, W - 132, strip_y0 + 36, stxt, sf_a, sub_col)

    # Bottom takeaway strip slides up last
    p_bot = _ease_out(max(0.0, (progress - 0.55) / 0.45))
    if p_bot > 0.02:
        bdy = int((1.0 - p_bot) * 36)
        draw_rounded(bd, (80, 916 + bdy, W - 80, 1018 + bdy), 20, LT_ORANGE_BG, outline=LT_ORANGE, width=2)
        bd.text((118, 948 + bdy), "승부처 체크", font=fnt(30, True), fill=LT_ORANGE)
        bd.line((290, 938 + bdy, 290, 996 + bdy), fill=(253, 186, 116), width=3)
        bt = "  ·  ".join(g.get("risk_chips", [])[:3]) + f"   |   {g.get('mid_line', '')}"
        bf, _ = fit_font(bd, bt, W - 430, 28, 20, True)
        bd.text((318, 948 + bdy), bt, font=bf, fill=LT_INK)

    return im.convert("RGB")


def render_outro_slide(sport, out_path):
    """Bright Light Editorial Outro Slide with sport-specific copy (v4.0)."""
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    im = Image.new("RGBA", (W, H), LT_BG + (255,))
    od = ImageDraw.Draw(im)
    od.rectangle((0, 0, W, 12), fill=accent)
    draw_rounded(od, (670, 132, 1250, 202), 35, accent)
    draw_text_center(od, W // 2, 148, "APEXJUDGE · 경기판단 챌린지", fnt(32, True), (255, 255, 255))
    draw_text_center(od, W // 2, 256, "데이터로 스포츠를 읽는 가장 빠른 방법", fnt(58, True), LT_INK)

    outro_sub = (
        "전체 18대 지표 · 30팀 리그 순위 · 결장 브리핑 100% 무료 공개"
        if is_nba else
        "전체 18대 지표 · 최근 5G 실전 폼 · 결장 브리핑 100% 무료 공개"
    )
    draw_text_center(od, W // 2, 344, outro_sub, fnt(33, True), LT_SUB)

    if is_nba:
        feats = [
            ("18대 AI 퀀트 지표", "NBA 18대 핵심 지표 & 30팀 순위\n100% 무료 실시간 갱신", LT_BLUE),
            ("6축 변수 경보", "B2B·4일 3경기 일정 피로\n실시간 결장·로테이션 한눈에 체크", LT_ORANGE),
            ("100% 무료 · 순수 데이터", "금전 거래·사행성 완전 무관\n순수 스포츠 데이터 연구소", LT_GREEN),
        ]
    else:
        feats = [
            ("18대 AI 퀀트 지표", "유럽 축구 18대 지표 & 리그 데이터\n100% 무료 실시간 갱신", LT_BLUE),
            ("최근 5G · 6축 경보", "거품·불운 반등 팀 판별\n일정 피로·결장 변수 한눈에 체크", LT_ORANGE),
            ("100% 무료 · 순수 데이터", "금전 거래·사행성 완전 무관\n순수 스포츠 데이터 연구소", LT_GREEN),
        ]

    for i, (ft, fd, col) in enumerate(feats):
        x0 = 150 + i * 560
        _draw_shadow_card(im, (x0, 448, x0 + 500, 684), 24, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=20, offset=7)
        od = ImageDraw.Draw(im)
        draw_rounded(od, (x0, 448, x0 + 500, 462), 7, col)
        draw_text_center(od, x0 + 250, 496, ft, fnt(33, True), col)
        for li, ln in enumerate(fd.split("\n")):
            draw_text_center(od, x0 + 250, 562 + li * 42, ln, fnt(26, False), LT_INK)

    draw_rounded(od, (430, 766, 1490, 910), 28, accent)
    draw_text_center(od, W // 2, 794, "고정 댓글 링크 바로가기  →  apexjudge.com", fnt(42, True), (255, 255, 255))
    draw_text_center(od, W // 2, 858, "금전 거래·사행성 무관 · 100% 무료 순수 스포츠 데이터 분석 사이트", fnt(24, True), LT_YELLOW)
    im.convert("RGB").save(out_path, quality=95)


def render_shorts_graphics(games, sport, date_label, thumb_hook, short_dir, logo_dir):
    """Bright Light Editorial 9:16 Shorts (1080x1920) with balanced 3-column bottom tiles."""
    SW, SH = 1080, 1920
    is_nba = (sport == "nba")
    accent = LT_BLUE if is_nba else LT_GREEN
    accent_bg = LT_BLUE_BG if is_nba else LT_GREEN_BG
    hero = max(games, key=lambda x: abs(x.get("gap", 0)))

    # --- Short Slide 1: Hook + Dual Team Cards + Market vs AI ---
    s1 = Image.new("RGBA", (SW, SH), LT_BG + (255,))
    d1 = ImageDraw.Draw(s1)
    d1.rectangle((0, 0, SW, 16), fill=accent)
    draw_rounded(d1, (220, 74, SW - 220, 142), 34, accent)
    draw_text_center(d1, SW // 2, 90, f"{date_label[5:]} {'NBA' if is_nba else '유럽 축구'} AI 핵심 브리핑", fnt(32, True), (255, 255, 255))

    hf, _ = fit_font(d1, thumb_hook, SW - 100, 62, 36, True)
    draw_text_center(d1, SW // 2, 186, thumb_hook, hf, LT_INK)

    # Dual floating team cards
    _draw_shadow_card(s1, (54, 310, SW // 2 - 22, 840), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=22, offset=7)
    _draw_shadow_card(s1, (SW // 2 + 22, 310, SW - 54, 840), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=22, offset=7)
    d1 = ImageDraw.Draw(s1)
    draw_rounded(d1, (54, 310, SW // 2 - 22, 326), 8, LT_GREEN)
    draw_rounded(d1, (SW // 2 + 22, 310, SW - 54, 326), 8, LT_BLUE)

    lh = get_logo(hero.get("logo_h"), logo_dir, hero["ko_h"])
    la = get_logo(hero.get("logo_a"), logo_dir, hero["ko_a"])
    lcx, rcx = (54 + SW // 2 - 22) // 2, (SW // 2 + 22 + SW - 54) // 2
    draw_text_center(d1, lcx, 354, "HOME", fnt(26, True), LT_GREEN)
    paste_logo(s1, lh, lcx, 520, 200)
    d1 = ImageDraw.Draw(s1)
    fh1, _ = fit_font(d1, hero["ko_h"], 410, 52, 30, True)
    draw_text_center(d1, lcx, 650, hero["ko_h"], fh1, LT_INK)
    draw_text_center(d1, lcx, 730, hero.get("rec_h", ""), fnt(28, True), LT_SUB)

    draw_text_center(d1, rcx, 354, "AWAY", fnt(26, True), LT_BLUE)
    paste_logo(s1, la, rcx, 520, 200)
    d1 = ImageDraw.Draw(s1)
    fa1, _ = fit_font(d1, hero["ko_a"], 410, 52, 30, True)
    draw_text_center(d1, rcx, 650, hero["ko_a"], fa1, LT_INK)
    draw_text_center(d1, rcx, 730, hero.get("rec_a", ""), fnt(28, True), LT_SUB)

    draw_rounded(d1, (SW // 2 - 48, 527, SW // 2 + 48, 623), 48, LT_ORANGE, outline=LT_CARD, width=6)
    draw_text_center(d1, SW // 2, 553, "VS", fnt(38, True), (255, 255, 255))

    # Big Market vs AI comparison card
    _draw_shadow_card(s1, (54, 892, SW - 54, 1460), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=22, offset=7)
    d1 = ImageDraw.Draw(s1)
    draw_rounded(d1, (260, 932, SW - 260, 992), 30, LT_RED_BG, outline=LT_RED, width=2)
    draw_text_center(d1, SW // 2, 945, f"시장-AI {abs(hero.get('gap', 0)):.1f}%p 시각 차!", fnt(30, True), LT_RED)

    draw_text_center(d1, 290, 1044, "시장 기대 승률", fnt(30, True), LT_SUB)
    draw_text_center(d1, 290, 1106, f"{hero['fav_shin']:.0f}%", fnt(108, True), LT_BLUE)
    draw_text_center(d1, 290, 1244, hero["fav_name"], fnt(32, True), LT_INK)

    draw_text_center(d1, SW // 2, 1134, "→", fnt(76, True), LT_ORANGE)

    draw_text_center(d1, SW - 290, 1044, "AI 모델 승률", fnt(30, True), LT_SUB)
    draw_text_center(d1, SW - 290, 1106, f"{hero['fav_mod']:.0f}%", fnt(108, True), LT_GREEN)
    draw_text_center(d1, SW - 290, 1244, "18대 지표 반영", fnt(30, True), LT_SUB)

    draw_text_center(d1, SW // 2, 1344, f"왜 {abs(hero.get('gap', 0)):.1f}%p나 차이가 날까? 데이터 근거 공개!", fnt(30, True), LT_INK)
    draw_text_center(d1, SW // 2, SH - 140, "경기판단 챌린지  ·  apexjudge.com", fnt(30, True), LT_SUB)
    s1.convert("RGB").save(os.path.join(short_dir, "short_01_hook.png"), quality=95)

    # --- Short Slide 2: Airy 3-Metric Cards + Balanced 3-Column Bottom Tiles ---
    s2 = Image.new("RGBA", (SW, SH), LT_BG + (255,))
    d2 = ImageDraw.Draw(s2)
    d2.rectangle((0, 0, SW, 16), fill=accent)
    draw_rounded(d2, (56, 62, 340, 126), 32, accent)
    draw_text_center(d2, 198, 76, "핵심 데이터 근거", fnt(32, True), (255, 255, 255))
    d2.text((366, 70), f"{hero['ko_h']} vs {hero['ko_a']}", font=fnt(44, True), fill=LT_INK)
    draw_text_center(d2, SW // 2, 152, hero.get("hero_title", "18대 지표 핵심 매치업"), fnt(29, True), accent)

    sy = 216
    for idx_c, c in enumerate(hero.get("hero_cards", [])[:3]):
        ch = 350
        _draw_shadow_card(s2, (48, sy, SW - 48, sy + ch), 28, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=20, offset=6)
        d2 = ImageDraw.Draw(s2)
        d2.text((84, sy + 24), c["title"], font=fnt(35, True), fill=LT_INK)
        if c.get("badge"):
            bw = _tw(d2, c["badge"], fnt(24, True)) + 30
            draw_rounded(d2, (SW - 84 - bw, sy + 26, SW - 84, sy + 64), 16, accent_bg)
            draw_text_center(d2, SW - 84 - bw // 2, sy + 32, c["badge"], fnt(24, True), accent)
        sub_lbl = c.get("sub_label", ("속도" if (is_nba and idx_c == 2) else ("허용" if is_nba else "")))
        scol = LT_CYAN if sub_lbl == "속도" else LT_RED
        for ri, (tag, tcol, val, sub) in enumerate([
            (f"[홈] {hero['ko_h']}", LT_GREEN, c["h_val"], c.get("h_sub", "")),
            (f"[원정] {hero['ko_a']}", LT_BLUE, c["a_val"], c.get("a_sub", "")),
        ]):
            ry = sy + 90 + ri * 122
            draw_rounded(d2, (76, ry, SW - 76, ry + 106), 18, LT_TINT, outline=LT_BORDER, width=1)
            d2.text((102, ry + 12), tag, font=fnt(25, True), fill=tcol)
            vf_s, _ = fit_font(d2, str(val), 410, 39, 26, True)
            d2.text((102, ry + 48), str(val), font=vf_s, fill=LT_INK)
            if sub:
                stxt = f"{sub_lbl} {sub}" if (sub_lbl and sub_lbl not in str(sub)) else str(sub)
                sf_s, _ = fit_font(d2, stxt, 440, 38, 24, True)
                draw_text_right(d2, SW - 102, ry + 34, stxt, sf_s, scol)
        sy += ch + 28

    # Balanced 3-Column Horizontal Tiles (NO empty right space!)
    _draw_shadow_card(s2, (48, sy + 6, SW - 48, sy + 268), 26, fill=LT_CARD, outline=LT_RED, width=2, shadow_alpha=18, offset=6)
    d2 = ImageDraw.Draw(s2)
    draw_text_center(d2, SW // 2, sy + 26, "▲ 경기 핵심 체크 변수", fnt(32, True), LT_RED)

    chips = hero.get("risk_chips", [])
    if is_nba:
        t_labels = ["일정 · 휴식", "결장 변수", "시장-AI 차"]
        t_vals = [
            chips[0].replace("양 팀 ", "") if len(chips) > 0 else "정상 휴식",
            chips[1].replace("결장 ", "") if len(chips) > 1 else "확인 필요",
            f"{abs(hero.get('gap', 0)):.1f}%p",
        ]
    else:
        t_labels = ["핵심 변수 1", "핵심 변수 2", "시장-AI 차"]
        t_vals = [
            chips[0] if len(chips) > 0 else "전력 점검",
            chips[1] if len(chips) > 1 else "최근 5G 폼",
            f"{abs(hero.get('gap', 0)):.1f}%p",
        ]
    t_cols = [LT_GREEN, LT_ORANGE, LT_RED]
    t_bgs = [LT_GREEN_BG, LT_ORANGE_BG, LT_RED_BG]
    tx0, t_gap = 74, 18
    tw_tile = (SW - 148 - t_gap * 2) // 3
    ty0, ty1 = sy + 82, sy + 236
    for ti in range(3):
        x0 = tx0 + ti * (tw_tile + t_gap)
        x1 = x0 + tw_tile
        cx = (x0 + x1) // 2
        draw_rounded(d2, (x0, ty0, x1, ty1), 18, t_bgs[ti], outline=t_cols[ti], width=2)
        draw_text_center(d2, cx, ty0 + 24, t_labels[ti], fnt(23, True), LT_SUB)
        vf_t, _ = fit_font(d2, t_vals[ti], tw_tile - 20, 34, 20, True)
        draw_text_center(d2, cx, ty0 + 78, t_vals[ti], vf_t, t_cols[ti])

    draw_text_center(d2, SW // 2, SH - 140, "경기판단 챌린지  ·  apexjudge.com", fnt(30, True), LT_SUB)
    s2.convert("RGB").save(os.path.join(short_dir, "short_02_data.png"), quality=95)

    # --- Short Slide 3: Today Full Lineup + CTA ---
    s3 = Image.new("RGBA", (SW, SH), LT_BG + (255,))
    d3 = ImageDraw.Draw(s3)
    d3.rectangle((0, 0, SW, 16), fill=accent)
    draw_rounded(d3, (230, 74, SW - 230, 140), 33, accent)
    draw_text_center(d3, SW // 2, 88, f"오늘 전 경기 ({len(games)}경기) 분석", fnt(32, True), (255, 255, 255))

    ly = 196
    show_g = games[:6]
    for g in show_g:
        _draw_shadow_card(s3, (56, ly, SW - 56, ly + 114), 20, fill=LT_CARD, outline=LT_BORDER, width=2, shadow_alpha=16, offset=5)
        d3 = ImageDraw.Draw(s3)
        glh = get_logo(g.get("logo_h"), logo_dir, g["ko_h"])
        gla = get_logo(g.get("logo_a"), logo_dir, g["ko_a"])
        paste_logo(s3, glh, 124, ly + 57, 62)
        paste_logo(s3, gla, SW - 124, ly + 57, 62)
        d3 = ImageDraw.Draw(s3)
        draw_text_center(d3, SW // 2, ly + 34, f"{_short_team(g['ko_h'])}  vs  {_short_team(g['ko_a'])}", fnt(36, True), LT_INK)
        ly += 132

    if len(games) > 6:
        draw_text_center(d3, SW // 2, ly + 6, f"+ 외 {len(games) - 6}경기 포함 전 경기 본편 수록", fnt(28, True), accent)
        ly += 52

    cta_y = max(ly + 30, 1080)
    _draw_shadow_card(s3, (56, cta_y, SW - 56, cta_y + 340), 30, fill=LT_CARD, outline=accent, width=3, shadow_alpha=24, offset=8)
    d3 = ImageDraw.Draw(s3)
    draw_text_center(d3, SW // 2, cta_y + 42, f"전체 {len(games)}경기 상세 본편 영상은?", fnt(40, True), LT_INK)
    draw_rounded(d3, (126, cta_y + 124, SW - 126, cta_y + 214), 45, accent)
    draw_text_center(d3, SW // 2, cta_y + 148, "▼ 아래 관련 영상 링크 클릭!", fnt(36, True), (255, 255, 255))
    draw_text_center(d3, SW // 2, cta_y + 248, "전체 18대 지표 · 실시간 결장 브리핑 100% 무료", fnt(27, True), LT_SUB)
    draw_text_center(d3, SW // 2, cta_y + 290, "apexjudge.com (고정 댓글 바로가기)", fnt(26, True), accent)
    s3.convert("RGB").save(os.path.join(short_dir, "short_03_cta.png"), quality=95)


def _split_tts_chunks(clean_text, max_len=210):
    """긴 나레이션 문단을 문장 단위로 2개 이하 짧은 청크로 분할해 Gemini TTS 타임아웃 방지"""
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


async def synth_tts(text, out_mp3, voice="ko-KR-HyunsuMultilingualNeural", rate="+6%"):
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if api_key:
        try:
            _synth_gemini_tts(text, out_mp3, api_key)
            await asyncio.sleep(0.6)
            return
        except Exception as e:
            print(f"[TTS] Gemini TTS 폴백 -> edge-tts ({e})")
    import edge_tts
    clean = tts_clean(text)
    voices = []
    for v in (voice, "ko-KR-InJoonNeural", "ko-KR-SunHiNeural"):
        if v not in voices:
            voices.append(v)
    last_err = None
    for v in voices:
        for attempt in range(1, 3):
            try:
                comm = edge_tts.Communicate(clean, v, rate=rate)
                await comm.save(out_mp3)
                await asyncio.sleep(0.6)
                return
            except Exception as e:
                last_err = e
                print(f"[TTS] edge-tts ({v}) 재시도 {attempt}/2 ({e})")
                await asyncio.sleep(2.5 * attempt)
    raise last_err


def get_dur(audio_path):
    res = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", audio_path],
        capture_output=True, text=True, check=True
    )
    return float(res.stdout.strip())


def render_motion_segment_mp4(frame_fn, audio_mp3, out_mp4, tmp_dir, motion_sec=1.0, fps=24):
    """0원 초고속 모션 그래픽: 앞 1.0초만 Pillow 24fps 렌더링 + 나머지 시간은 마지막 정지 프레임 홀드 + 오디오 합성."""
    dur = get_dur(audio_mp3)
    total_dur = max(dur + 0.45, motion_sec + 0.2)
    os.makedirs(tmp_dir, exist_ok=True)

    n_frames = max(2, int(round(motion_sec * fps)))
    for fi in range(n_frames):
        p = fi / (n_frames - 1)
        im = frame_fn(p)
        im.save(os.path.join(tmp_dir, f"f_{fi:03d}.jpg"), quality=92)
    last_jpg = os.path.join(tmp_dir, f"f_{n_frames - 1:03d}.jpg")

    mot_mp4 = os.path.join(tmp_dir, "mot.mp4")
    tail_mp4 = os.path.join(tmp_dir, "tail.mp4")
    tail_dur = max(0.15, total_dur - motion_sec)

    subprocess.run([
        "ffmpeg", "-y", "-framerate", str(fps), "-i", os.path.join(tmp_dir, "f_%03d.jpg"),
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-r", str(fps), mot_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    subprocess.run([
        "ffmpeg", "-y", "-loop", "1", "-t", f"{tail_dur:.3f}", "-i", last_jpg,
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-r", str(fps), tail_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    clist = os.path.join(tmp_dir, "c.txt")
    with open(clist, "w") as cf:
        cf.write(f"file '{mot_mp4}'\nfile '{tail_mp4}'\n")

    vid_only = os.path.join(tmp_dir, "vid.mp4")
    subprocess.run([
        "ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", clist, "-c", "copy", vid_only
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    subprocess.run([
        "ffmpeg", "-y", "-i", vid_only, "-i", audio_mp3,
        "-c:v", "copy", "-c:a", "aac", "-b:a", "192k", "-ar", "44100", "-ac", "2",
        "-t", f"{total_dur:.3f}", out_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return total_dur


def render_static_segment_mp4(img_path, audio_mp3, out_mp4, fps=24):
    dur = get_dur(audio_mp3)
    total_dur = dur + 0.45
    subprocess.run([
        "ffmpeg", "-y", "-loop", "1", "-t", f"{total_dur:.3f}", "-i", img_path, "-i", audio_mp3,
        "-vf", f"fade=t=in:st=0:d=0.22:color=0xF2F7FA,fade=t=out:st={max(0, total_dur - 0.18):.3f}:d=0.18:color=0xF2F7FA",
        "-c:v", "libx264", "-preset", "veryfast", "-pix_fmt", "yuv420p", "-r", str(fps),
        "-c:a", "aac", "-b:a", "192k", "-ar", "44100", "-ac", "2", "-shortest", out_mp4
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return total_dur


async def build_shorts_video(games, sport, date_label, thumb_hook, out_root, work, logo_dir):
    short_dir = os.path.join(work, "shorts_slides")
    short_aud = os.path.join(work, "shorts_audio")
    short_clp = os.path.join(work, "shorts_clips")
    os.makedirs(short_dir, exist_ok=True)
    os.makedirs(short_aud, exist_ok=True)
    os.makedirs(short_clp, exist_ok=True)

    render_shorts_graphics(games, sport, date_label, thumb_hook, short_dir, logo_dir)
    hero = max(games, key=lambda x: abs(x.get("gap", 0)))
    sport_kr = "NBA" if sport == "nba" else "유럽 축구"

    t1 = f"{format_date_ko(date_label)} {sport_kr} 빅매치, {wa_gwa(hero['ko_h'])} {hero['ko_a']}! 시장은 {hero['fav_name']} 승률을 {hero['fav_shin']:.0f}퍼센트로 보지만 AI는 {hero['fav_mod']:.0f}퍼센트로 무려 {abs(hero['gap']):.1f}퍼센트포인트 다르게 판단했습니다."
    t2 = hero.get("script_b", hero["script"]).split(".")[0] + ". " + (hero.get("script_b", hero["script"]).split(".")[1] if len(hero.get("script_b", hero["script"]).split(".")) > 1 else "") + "."
    t3 = f"오늘 전 경기({len(games)}경기) 상세 분석은 아래 관련 영상 본편에서, 무료 18대 지표는 고정 댓글 경기판단 챌린지에서 바로 확인하세요."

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

    out_shorts = os.path.join(out_root, f"apexjudge_{sport}_{date_label}_shorts.mp4")
    subprocess.run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", clist, "-c", "copy", out_shorts],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    sh_title = f"[{date_label[5:]} {sport_kr} 쇼츠] {hero['ko_h']} vs {hero['ko_a']} | AI가 {abs(hero['gap']):.1f}%p 다르게 본 이유 #Shorts"
    sh_tags = f"#{sport_kr.replace(' ', '')} #Shorts #AI스포츠분석 #경기판단챌린지 #ApexJudge"
    return out_shorts, total_sh, sh_title, sh_tags


async def build_video(sport, max_games, out_root):
    os.makedirs(out_root, exist_ok=True)
    api = NBA_API if sport == "nba" else SOCCER_API
    raw = fetch_json(api)
    # v4.0 전 경기 수록 원칙: 기본값(0 또는 레거시 5)이면 해당 날짜 전 경기 전체 수록
    eff_max = 0 if (not max_games or max_games == 5) else max_games
    selected = select_upcoming_games(raw, sport, max_games=eff_max)
    if not selected:
        print(f"예정된 {sport} 경기가 없습니다.")
        return

    used_closers = set()
    games = [normalize_game(m, sport, idx=i, used_closers=used_closers) for i, m in enumerate(selected, 1)]
    date_label = games[0]["date_full"]
    thumb_hook, title_main, title_alts = generate_curiosity_titles(games, sport, date_label)

    work = tempfile.mkdtemp(prefix=f"aj_v4_{sport}_")
    slide_dir = os.path.join(work, "slides")
    audio_dir = os.path.join(work, "audio")
    clip_dir = os.path.join(work, "clips")
    logo_dir = os.path.join(work, "logos")
    for d in (slide_dir, audio_dir, clip_dir, logo_dir):
        os.makedirs(d, exist_ok=True)

    # 1. Thumbnail + Dev Intro + Outro static images
    thumb_path = os.path.join(out_root, f"apexjudge_{sport}_{date_label}_thumb.png")
    render_thumbnail_v2(games, sport, date_label, thumb_hook, thumb_path, logo_dir)
    dev_img_p = os.path.join(slide_dir, "slide_00_dev.png")
    render_dev_slide(games, sport, date_label, thumb_hook, dev_img_p)
    outro_img_p = os.path.join(slide_dir, "slide_99_outro.png")
    render_outro_slide(sport, outro_img_p)

    # Preload isometric illustration once for fast motion frames
    ip = _asset_path("intro_illus_nba.png" if sport == "nba" else "intro_illus_soccer.png")
    illus_cache = Image.open(ip).convert("RGBA").resize((800, 800), Image.LANCZOS) if ip else None

    sport_kr = "NBA" if sport == "nba" else "유럽 축구"
    focus_kr = "18대 지표와 30팀 리그 순위" if sport == "nba" else "최근 5경기 실전 경기력과 6축 변수"
    dev_intro_path = _asset_path("dev_intro.mp3")

    clip_paths = []
    chapters = []
    cur_t = 0.0

    # 0. Developer voice intro (if dev_intro.mp3 exists)
    if dev_intro_path:
        cp0 = os.path.join(clip_dir, "clip_00_dev.mp4")
        d0 = render_static_segment_mp4(dev_img_p, dev_intro_path, cp0)
        clip_paths.append(cp0)
        chapters.append("00:00 개발자 브리핑 안내")
        cur_t += d0
        intro_tts = f"{format_date_ko(date_label)} {tts_clean(sport_kr)} 전 경기, 총 {len(games)}경기를 {focus_kr} 위주로 핵심만 빠르게 짚어드리겠습니다."
    else:
        intro_tts = f"안녕하세요, 경기판단 챌린지입니다. {format_date_ko(date_label)} {tts_clean(sport_kr)} 전 경기, 총 {len(games)}경기를 {focus_kr} 위주로 짚어드립니다."

    # 1. Animated Opening Overview Slide (1.0s motion)
    aud_intro = os.path.join(audio_dir, "seg_00_intro.mp3")
    await synth_tts(intro_tts, aud_intro)
    mm, ss = divmod(int(round(cur_t)), 60)
    chapters.append(f"{mm:02d}:{ss:02d} 오늘의 {sport_kr} 전 경기({len(games)}경기) 요약")
    cp_intro = os.path.join(clip_dir, "clip_00_intro.mp4")
    d_intro = render_motion_segment_mp4(
        lambda p: render_intro_overview_frame(games, sport, date_label, logo_dir, progress=p, illus_cache=illus_cache),
        aud_intro, cp_intro, os.path.join(clip_dir, "m_00"), motion_sec=1.0, fps=24
    )
    clip_paths.append(cp_intro)
    cur_t += d_intro

    # 2. Per-Game 2-Slide Motion Split (Slide A: Matchup+WinProb / Slide B: 3-Metrics+Risk)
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

    # 3. Outro Slide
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

    # Concatenate all long-form clips cleanly
    concat_txt = os.path.join(clip_dir, "concat_all.txt")
    with open(concat_txt, "w") as cf:
        for cp in clip_paths:
            cf.write(f"file '{cp}'\n")
    out_mp4 = os.path.join(out_root, f"apexjudge_{sport}_{date_label}.mp4")
    subprocess.run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", concat_txt, "-c", "copy", out_mp4],
                   check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    # 4. Build 9:16 Shorts Video
    out_shorts, sh_dur, sh_title, sh_tags = await build_shorts_video(games, sport, date_label, thumb_hook, out_root, work, logo_dir)

    # 5. Upload Guide Text
    upload_txt = os.path.join(out_root, f"apexjudge_{sport}_{date_label}_youtube_upload.txt")
    with open(upload_txt, "w", encoding="utf-8") as uf:
        uf.write(f"[롱폼 추천 제목]\n{title_main}\n\n")
        uf.write("[대안 제목]\n" + "\n".join(f"- {t}" for t in title_alts) + "\n\n")
        uf.write("[롱폼 설명란]\n")
        uf.write("데이터로 스포츠를 읽는 경기판단 챌린지(ApexJudge)입니다.\n")
        uf.write(f"{date_label} {sport_kr} 전 경기({len(games)}경기)를 {focus_kr} 중심으로 핵심만 정리했습니다.\n\n")
        uf.write("▶ 무료 전체 18대 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write("▶ 100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터 연구소\n")
        uf.write("▶ 네이버 블로그(The라운드): https://blog.naver.com/apexjudge\n\n")
        uf.write("[타임라인]\n" + "\n".join(chapters) + "\n\n")
        uf.write("※ 본 영상은 스포츠 경기 데이터 분석 및 관전 정보 제공을 목적으로 합니다.\n")
        uf.write(f"#{sport_kr.replace(' ', '')} #스포츠데이터 #AI분석 #경기판단챌린지 #ApexJudge\n\n")
        uf.write("[고정 댓글]\n")
        if sport == "nba":
            uf.write("오늘 다룬 전 경기의 18대 AI 퀀트 지표와 30팀 리그 순위·실시간 결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        else:
            uf.write("오늘 다룬 전 경기의 18대 AI 퀀트 지표와 최근 5경기 실전 데이터·결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")
        uf.write("※ 경기판단 챌린지는 금전 거래나 사행성과 전혀 무관한 100% 무료 순수 AI 스포츠 데이터 분석 사이트입니다.\n\n")
        uf.write("============================================================\n")
        uf.write(f"[쇼츠(Shorts) 전용 업로드 정보 · 세로 9:16 · 약 {sh_dur:.0f}초]\n")
        uf.write("============================================================\n")
        uf.write(f"[쇼츠 제목]\n{sh_title}\n\n")
        uf.write("[쇼츠 설명란]\n")
        uf.write(f"{date_label} {sport_kr} 오늘의 핵심 빅매치 30초 AI 데이터 요약입니다.\n")
        uf.write(f"전체 {len(games)}경기 상세 분석은 관련 영상(본편)에서 확인하세요!\n")
        uf.write("▶ 무료 전체 18대 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write(f"{sh_tags}\n\n")
        uf.write("[쇼츠 고정 댓글]\n")
        uf.write("전체 경기 18대 AI 지표와 실시간 결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")

    print("v4.0 완료!", out_mp4, out_shorts, thumb_path, upload_txt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sport", choices=["nba", "soccer"], default="nba")
    ap.add_argument("--max-games", type=int, default=0)
    ap.add_argument("--out-dir", default="yt_output")
    args = ap.parse_args()
    asyncio.run(build_video(args.sport, args.max_games, args.out_dir))


if __name__ == "__main__":
    main()
