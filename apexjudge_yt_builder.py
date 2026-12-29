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
import json
import os
import re
import subprocess
import sys
import urllib.request
from datetime import datetime, timezone, timedelta
from io import BytesIO

from PIL import Image, ImageDraw, ImageFont, ImageFilter

KST = timezone(timedelta(hours=9))

API_URLS = {
    "nba": "https://apexjudge.com/api/nba/matches",
    "soccer": "https://apexjudge.com/api/soccer/matches",
}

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
        first_ms = upcoming[0]["_utcMs"]
        pool = [m for m in upcoming if m["_utcMs"] - first_ms <= 48 * 3600 * 1000]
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
        selected = pool[:max_games]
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


def render_thumbnail_v2(games, sport, date_label, thumb_hook, out_path, logo_dir):
    """안 A: 고클릭률 '핵심 1경기 + 초대형 숫자 반전' 포스터형 유튜브 썸네일 (100% 자동 생성)"""
    W, H = 1280, 720
    is_nba = (sport == "nba")
    accent = (249, 115, 22, 255) if is_nba else (56, 189, 248, 255)
    pill_bg = (234, 88, 12, 255) if is_nba else (29, 78, 216, 255)
    spec = _build_poster_spec(games, sport, date_label)

    THEMES = {
        "crimson": {
            "glow": (239, 68, 68), "card_bg": (38, 18, 28, 234), "border": (248, 113, 113, 220),
            "hdr_bg": (127, 29, 29, 225), "hdr_fg": (254, 226, 226, 255),
            "val_fg": (255, 255, 255, 255), "sub_fg": (252, 165, 165, 255),
        },
        "emerald": {
            "glow": (16, 185, 129), "card_bg": (12, 42, 38, 238), "border": (52, 211, 153, 235),
            "hdr_bg": (6, 95, 70, 230), "hdr_fg": (209, 250, 229, 255),
            "val_fg": (110, 231, 183, 255), "sub_fg": (236, 253, 245, 255),
        },
        "blue": {
            "glow": (59, 130, 246), "card_bg": (15, 29, 58, 236), "border": (96, 165, 250, 225),
            "hdr_bg": (30, 64, 175, 230), "hdr_fg": (219, 234, 254, 255),
            "val_fg": (255, 255, 255, 255), "sub_fg": (191, 219, 254, 255),
        },
        "amber": {
            "glow": (245, 158, 11), "card_bg": (44, 28, 14, 236), "border": (251, 191, 36, 230),
            "hdr_bg": (146, 64, 14, 230), "hdr_fg": (254, 243, 199, 255),
            "val_fg": (253, 224, 71, 255), "sub_fg": (254, 243, 199, 255),
        },
    }
    lt = THEMES[spec["l_theme"]]
    rt = THEMES[spec["r_theme"]]

    base = Image.new("RGBA", (W, H), (7, 11, 22, 255))
    px = base.load()
    for y in range(H):
        t = y / H
        r, g, b = int(7 + 10 * t), int(11 + 15 * t), int(24 + 26 * t)
        for x in range(W):
            px[x, y] = (r, g, b, 255)

    glow = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    gd = ImageDraw.Draw(glow)
    for rad, a in [(340, 22), (235, 34), (145, 42)]:
        gd.ellipse((300 - rad, 420 - rad, 300 + rad, 420 + rad), fill=(*lt["glow"], a))
        gd.ellipse((980 - rad, 420 - rad, 980 + rad, 420 + rad), fill=(*rt["glow"], a))
    for rad, a in [(420, 14), (250, 18)]:
        gd.ellipse((640 - rad, 165 - rad // 2, 640 + rad, 165 + rad // 2), fill=(250, 204, 21, a))
    glow = glow.filter(ImageFilter.GaussianBlur(55))
    img = Image.alpha_composite(base, glow)

    overlay = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    od = ImageDraw.Draw(overlay)
    for x in range(-H, W, 72):
        od.line([(x, H), (x + H // 2, 0)], fill=(255, 255, 255, 9), width=2)
    img = Image.alpha_composite(img, overlay)
    d = ImageDraw.Draw(img)

    d.rectangle((0, 0, W, 10), fill=accent)
    draw_rounded(d, (40, 26, 376, 76), 12, pill_bg)
    tp_fn, _ = fit_font(d, spec["top_pill"], 312, 27, min_sz=20, bold=True)
    _draw_center_mid_shadow(d, 208, 51, spec["top_pill"], tp_fn, (255, 255, 255, 255), offset=(2, 2))

    draw_rounded(d, (W - 280, 26, W - 40, 76), 12, (22, 34, 62, 225), outline=(71, 85, 105, 255), width=2)
    _draw_center_mid_shadow(d, W - 160, 51, "경기판단 챌린지", fnt(25, True), (203, 213, 225, 255), offset=(1, 1))

    full_head = spec["head_w"] + spec["head_y"]
    f_head, tot_w = fit_font(d, full_head, W - 80, 88, min_sz=54, bold=True)
    w1 = d.textbbox((0, 0), spec["head_w"], font=f_head)[2]
    hx = (W - tot_w) // 2
    hy = 104
    d.text((hx + 5, hy + 6), spec["head_w"], font=f_head, fill=(0, 0, 0, 220))
    d.text((hx, hy), spec["head_w"], font=f_head, fill=(255, 255, 255, 255))
    d.text((hx + w1 + 5, hy + 6), spec["head_y"], font=f_head, fill=(0, 0, 0, 220))
    d.text((hx + w1, hy), spec["head_y"], font=f_head, fill=(250, 204, 21, 255))

    lx0, ly0, lx1, ly1 = 44, 240, 544, 588
    rx0, ry0, rx1, ry1 = 736, 240, 1236, 588

    draw_rounded(d, (lx0, ly0, lx1, ly1), 28, lt["card_bg"], outline=lt["border"], width=3)
    draw_rounded(d, (lx0 + 24, ly0 + 22, lx1 - 24, ly0 + 72), 14, lt["hdr_bg"])
    ll_fn, _ = fit_font(d, spec["l_label"], (lx1 - lx0) - 72, 29, min_sz=21, bold=True)
    _draw_center_mid_shadow(d, (lx0 + lx1) // 2, ly0 + 47, spec["l_label"], ll_fn, lt["hdr_fg"], offset=(2, 2))
    lv_fn, _ = fit_font(d, spec["l_val"], (lx1 - lx0) - 48, 138, min_sz=82, bold=True)
    _draw_center_mid_shadow(d, (lx0 + lx1) // 2, ly0 + 186, spec["l_val"], lv_fn, lt["val_fg"], offset=(6, 7))
    ls_fn, _ = fit_font(d, spec["l_sub"], (lx1 - lx0) - 44, 27, min_sz=20, bold=True)
    _draw_center_mid_shadow(d, (lx0 + lx1) // 2, ly0 + 306, spec["l_sub"], ls_fn, lt["sub_fg"], offset=(2, 2))

    draw_rounded(d, (rx0, ry0, rx1, ry1), 28, rt["card_bg"], outline=rt["border"], width=4)
    draw_rounded(d, (rx0 + 24, ry0 + 22, rx1 - 24, ry0 + 72), 14, rt["hdr_bg"])
    rl_fn, _ = fit_font(d, spec["r_label"], (rx1 - rx0) - 72, 29, min_sz=21, bold=True)
    _draw_center_mid_shadow(d, (rx0 + rx1) // 2, ry0 + 47, spec["r_label"], rl_fn, rt["hdr_fg"], offset=(2, 2))
    rv_fn, _ = fit_font(d, spec["r_val"], (rx1 - rx0) - 48, 138, min_sz=82, bold=True)
    _draw_center_mid_shadow(d, (rx0 + rx1) // 2, ry0 + 186, spec["r_val"], rv_fn, rt["val_fg"], offset=(6, 7))
    rs_fn, _ = fit_font(d, spec["r_sub"], (rx1 - rx0) - 44, 27, min_sz=20, bold=True)
    _draw_center_mid_shadow(d, (rx0 + rx1) // 2, ry0 + 306, spec["r_sub"], rs_fn, rt["sub_fg"], offset=(2, 2))

    cx, cy = W // 2, 414
    arrow_pts = [
        (586, cy - 32), (642, cy - 32), (642, cy - 58),
        (700, cy),
        (642, cy + 58), (642, cy + 32), (586, cy + 32),
    ]
    d.polygon([(x + 4, y + 5) for x, y in arrow_pts], fill=(0, 0, 0, 195))
    d.polygon(arrow_pts, fill=(250, 204, 21, 255))

    draw_rounded(d, (554, 270, 726, 324), 16, (250, 204, 21, 255))
    mt_fn, _ = fit_font(d, spec["mid_top"], 154, 26, min_sz=19, bold=True)
    _draw_center_mid_shadow(d, cx, 297, spec["mid_top"], mt_fn, (15, 23, 42, 255), shadow=(0, 0, 0, 0), offset=(0, 0))

    draw_rounded(d, (558, 502, 722, 554), 16, (15, 23, 42, 242), outline=(250, 204, 21, 255), width=3)
    mb_fn, _ = fit_font(d, spec["mid_bot"], 148, 25, min_sz=19, bold=True)
    _draw_center_mid_shadow(d, cx, 528, spec["mid_bot"], mb_fn, (250, 204, 21, 255), offset=(1, 1))

    d.rectangle((0, 626, W, H), fill=(7, 11, 22, 248))
    d.line([(0, 626), (W, 626)], fill=(51, 65, 85, 255), width=2)
    draw_rounded(d, (40, 646, 254, 698), 12, (250, 204, 21, 255))
    _draw_center_mid_shadow(d, 147, 672, f"오늘 {spec['n']}경기 분석", fnt(25, True), (15, 23, 42, 255), shadow=(0, 0, 0, 0), offset=(0, 0))

    tk_fn, _ = fit_font(d, spec["ticker"], W - 316, 29, min_sz=21, bold=True)
    tbb = d.textbbox((0, 0), spec["ticker"], font=tk_fn)
    d.text((278, int(672 - (tbb[3] - tbb[1]) / 2 - tbb[1])), spec["ticker"], font=tk_fn, fill=(241, 245, 249, 255))

    img.convert("RGB").save(out_path, "PNG")


def render_intro_overview_slide(games, sport, date_label, thumb_hook, out_path, logo_dir):
    """영상 본편 인트로용 '오늘의 핵심 대진 한눈에 보기' 슬라이드 (1920x1080)"""
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = ORANGE if is_nba else BLUE
    accent_deep = ORANGE_DEEP if is_nba else BLUE_DEEP

    img = make_gradient_bg(W, H, (8, 14, 29), (18, 29, 54))
    draw = ImageDraw.Draw(img)
    draw.rectangle((0, 0, W, 12), fill=accent)
    draw_rounded(draw, (54, 42, 278, 122), 18, accent_deep)
    draw_text_center(draw, 166, 58, date_label[5:], fnt(42, True), WHITE)

    sport_tag = "NBA 18대 지표 · 30팀 순위" if is_nba else "유럽 축구 · 최근 5G 실전 폼"
    draw.text((308, 56), sport_tag, font=fnt(40, True), fill=accent)
    draw_text_right(draw, W - 54, 58, "경기판단 챌린지", fnt(36, True), MUTED)

    hf, _ = fit_font(draw, thumb_hook, W - 110, 62, min_sz=42, bold=True)
    draw.text((54, 152), thumb_hook, font=hf, fill=YELLOW)

    n = max(1, len(games))
    area_top, area_bot = 266, 968
    area_h = area_bot - area_top
    gap = 26 if n <= 3 else 18
    card_h = min(int((area_h - gap * (n - 1)) / n), 220)
    total_h = card_h * n + gap * (n - 1)
    start_y = area_top + int((area_h - total_h) / 2)

    team_fs = 54 if n <= 3 else (46 if n == 4 else 40)
    time_fs = 36 if n <= 3 else 30
    tag_fs = 34 if n <= 3 else 28
    logo_sz = 82 if n <= 3 else 62

    for i, g in enumerate(games):
        y0 = start_y + i * (card_h + gap)
        y1 = y0 + card_h
        cy = int((y0 + y1) / 2)
        draw_rounded(draw, (54, y0, W - 54, y1), 24, CARD_DARK, outline=CARD_BORDER, width=2)
        draw_rounded(draw, (54, y0, 72, y1), 8, accent)

        draw_rounded(draw, (96, cy - 34, 266, cy + 34), 14, (14, 23, 42), outline=accent, width=2)
        draw_text_center(draw, 181, cy - int(time_fs * 0.65), g["time"], fnt(time_fs, True), accent)

        lh = get_logo(g.get("logo_h"), logo_dir, f"{sport}_h_{g['ko_h']}")
        la = get_logo(g.get("logo_a"), logo_dir, f"{sport}_a_{g['ko_a']}")
        if lh:
            paste_logo(img, lh, 336, cy, logo_sz)
        draw.text((396 if lh else 306, cy - int(team_fs * 0.68)), g["ko_h"], font=fnt(team_fs, True), fill=WHITE)

        draw_rounded(draw, (774, cy - 30, 868, cy + 30), 14, accent_deep)
        draw_text_center(draw, 821, cy - 22, "VS", fnt(32, True), WHITE)

        if la:
            paste_logo(img, la, 936, cy, logo_sz)
        draw.text((996 if la else 906, cy - int(team_fs * 0.68)), g["ko_a"], font=fnt(team_fs, True), fill=WHITE)

        t_txt = g["thumb_tag"]
        tf, tw = fit_font(draw, t_txt, 430, tag_fs, min_sz=24, bold=True)
        pw = max(310, tw + 52)
        ph = 70 if n <= 3 else 58
        px0 = W - 84 - pw
        draw_rounded(draw, (px0, cy - ph // 2, W - 84, cy + ph // 2), 16, g["tag_bg"], outline=g.get("tag_border", g["tag_fg"]), width=2)
        draw_text_center(draw, int((px0 + W - 84) / 2), cy - int(tag_fs * 0.65), t_txt, tf, g["tag_fg"])

    draw.rectangle((0, H - 80, W, H), fill=(7, 11, 22))
    draw_text_center(draw, W // 2, H - 62, "apexjudge.com  ·  18대 AI 퀀트 지표 & 6축 변수 경보 100% 무료 공개", fnt(32, True), SUB_TXT)
    img.save(out_path, "PNG")


def render_all_graphics(games, sport, out_dir, slide_dir, logo_dir, thumb_hook):
    W, H = 1920, 1080
    is_nba = (sport == "nba")
    accent = ORANGE if is_nba else BLUE
    accent_deep = ORANGE_DEEP if is_nba else BLUE_DEEP
    sport_kr = "NBA" if is_nba else "유럽 축구"
    date_label = games[0]["date_full"] or datetime.now(KST).strftime("%Y-%m-%d")

    # 0. 개발자 오프닝 슬라이드 (다크 방송 스타일 통일)
    dev_img = make_gradient_bg(W, H)
    dd = ImageDraw.Draw(dev_img)
    dd.rectangle((0, 0, W, 12), fill=accent)
    draw_rounded(dd, (660, 150, 1260, 224), 37, accent_deep)
    draw_text_center(dd, W // 2, 166, "APEXJUDGE · 경기판단 챌린지", fnt(34, True), WHITE)
    draw_text_center(dd, W // 2, 280, f"{date_label[5:]} {sport_kr} 핵심 {len(games)}경기 AI 브리핑", fnt(62, True), WHITE)
    draw_text_center(dd, W // 2, 370, thumb_hook, fnt(42, True), YELLOW)
    draw_rounded(dd, (290, 470, 1630, 740), 28, CARD_DARK, outline=CARD_BORDER, width=2)
    draw_text_center(dd, W // 2, 520, "개발자 브리핑 안내", fnt(34, True), accent)
    draw_text_center(dd, W // 2, 588, "모든 경기 지표가 AI 데이터로 분석되는 만큼,", fnt(36, False), WHITE)
    dev_sub = "18대 핵심 지표와 30팀 순위, 결장·일정 변수를 알차게 정리해 드립니다." if is_nba else "최근 5경기 실전 흐름과 18대 핵심 지표를 알차게 정리해 드립니다."
    draw_text_center(dd, W // 2, 646, dev_sub, fnt(36, False), SUB_TXT)
    draw_rounded(dd, (500, 825, 1420, 905), 40, (14, 23, 42), outline=CARD_BORDER, width=2)
    draw_text_center(dd, W // 2, 846, "100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터", fnt(28, True), MUTED)
    dev_img.save(os.path.join(slide_dir, "slide_00_dev.png"))

    # 1. 썸네일 + 인트로 슬라이드
    thumb_path = os.path.join(out_dir, f"apexjudge_{sport}_{date_label}_thumb.png")
    render_thumbnail_v2(games, sport, date_label, thumb_hook, thumb_path, logo_dir)
    # 1920x1080 인트로 슬라이드는 오늘 전체 대진 한눈에 보기 전용 레이아웃으로 렌더링
    render_intro_overview_slide(games, sport, date_label, thumb_hook, os.path.join(slide_dir, "slide_00_intro.png"), logo_dir)

    # 2. 경기별 슬라이드 (모바일 고가독성 대형 폰트 + 최근 5G / 18대 지표 히어로 패널 중심!)
    for idx, g in enumerate(games):
        im = make_gradient_bg(W, H)
        d = ImageDraw.Draw(im)
        d.rectangle((0, 0, W, 10), fill=accent)

        # 최상단 헤더: 종목·순번 + 완화되고 또렷한 훅 배지
        draw_rounded(d, (44, 30, 224, 88), 14, accent_deep)
        draw_text_center(d, 134, 41, f"{sport_kr} {idx+1}/{len(games)}", fnt(30, True), WHITE)
        d.text((244, 41), f"{g['time']} KST · {g['league']}", font=fnt(30, True), fill=SUB_TXT)

        hb_font, hb_tw = fit_font(d, g["hook_badge"], 920, 30, min_sz=22, bold=True)
        hbw = hb_tw + 48
        draw_rounded(d, (W - 44 - hbw, 28, W - 44, 90), 16, g["tag_bg"], outline=g.get("tag_border", g["tag_fg"]), width=2)
        draw_text_center(d, int(W - 44 - hbw / 2), 40, g["hook_badge"], hb_font, WHITE)

        # 팀 매치업 헤더 박스 (y=108 ~ 248)
        draw_rounded(d, (44, 108, W - 44, 248), 22, CARD_DARK, outline=CARD_BORDER, width=2)
        lh = get_logo(g.get("logo_h"), logo_dir, f"{sport}_h_{g['ko_h']}")
        la = get_logo(g.get("logo_a"), logo_dir, f"{sport}_a_{g['ko_a']}")
        if lh:
            paste_logo(im, lh, 128, 178, 92)
        d.text((196 if lh else 86, 126), g["ko_h"], font=fnt(56, True), fill=EMERALD)
        d.text((196 if lh else 86, 198), f"HOME · {g['rec_h']}", font=fnt(26, False), fill=MUTED)

        draw_rounded(d, (895, 126, 1025, 184), 14, accent_deep)
        draw_text_center(d, 960, 134, "VS", fnt(36, True), WHITE)
        draw_text_center(d, 960, 196, g["mid_line"], fnt(28, True), YELLOW)

        if la:
            paste_logo(im, la, W - 128, 178, 92)
        rx_a = W - 196 if la else W - 86
        draw_text_right(d, rx_a, 126, g["ko_a"], font=fnt(56, True), fill=BLUE)
        draw_text_right(d, rx_a, 198, f"AWAY · {g['rec_a']}", font=fnt(26, False), fill=MUTED)

        # ★ HERO CENTER PANEL (y=268 ~ 722): 모바일에서도 큼직하게 읽히는 대형 3열 카드!
        draw_rounded(d, (44, 268, W - 44, 722), 24, (16, 26, 48), outline=accent, width=2)
        d.text((76, 286), f"★ {g['hero_title']}", font=fnt(34, True), fill=YELLOW)

        cards = g["hero_cards"]
        cw = (W - 88 - 64 - 40) // 3
        cy0, cy1 = 346, 696
        for ci, hc in enumerate(cards):
            cx0 = 76 + ci * (cw + 20)
            cx1 = cx0 + cw
            draw_rounded(d, (cx0, cy0, cx1, cy1), 20, CARD_DARK, outline=CARD_BORDER, width=2)
            # 카드 상단 제목 + 우세/판정 배지 (절대 겹치지 않도록 자동 폭 맞춤!)
            bf, b_tw = fit_font(d, hc["badge"], int(cw * 0.44), 24, min_sz=18, bold=True)
            bw = b_tw + 28
            max_title_w = cw - 22 - 18 - bw - 14
            tf_c, _ = fit_font(d, hc["title"], max(140, max_title_w), 30, min_sz=20, bold=True)
            d.text((cx0 + 22, cy0 + 18), hc["title"], font=tf_c, fill=WHITE)
            draw_rounded(d, (cx1 - 18 - bw, cy0 + 15, cx1 - 18, cy0 + 57), 12, hc["badge_bg"], outline=hc.get("badge_border", hc["badge_fg"]), width=2)
            draw_text_center(d, int(cx1 - 18 - bw / 2), cy0 + 21, hc["badge"], bf, WHITE)

            # 홈 팀 대형 수치 박스 (우측 허용/속도 텍스트 대형화 + 허용 붉은색 차별화 + 겹침 방지)
            draw_rounded(d, (cx0 + 18, cy0 + 74, cx1 - 18, cy0 + 196), 16, CARD_SUB)
            sub_pref = hc.get("sub_prefix", "허용 ")
            sub_col = hc.get("sub_col", ROSE)
            h_lbl = f"[홈] {g['ko_h']}"
            if hc.get("h_tag"):
                htf, _ = fit_font(d, h_lbl, int(cw * 0.50), 26, min_sz=20, bold=True)
                d.text((cx0 + 30, cy0 + 86), h_lbl, font=htf, fill=EMERALD)
                draw_text_right(d, cx1 - 30, cy0 + 86, hc["h_tag"], font=fnt(26, True), fill=hc.get("h_tag_col", YELLOW))
            elif hc.get("h_sub"):
                sub_txt_h = f"{sub_pref}{hc['h_sub']}"
                sf_h, sw_h = fit_font(d, sub_txt_h, int(cw * 0.54), 28, min_sz=22, bold=True)
                htf, _ = fit_font(d, h_lbl, max(120, cw - 76 - sw_h), 26, min_sz=19, bold=True)
                d.text((cx0 + 30, cy0 + 86), h_lbl, font=htf, fill=EMERALD)
                draw_text_right(d, cx1 - 30, cy0 + 84, sub_txt_h, font=sf_h, fill=sub_col)
            else:
                d.text((cx0 + 30, cy0 + 86), h_lbl, font=fnt(26, True), fill=EMERALD)
            val_font_h = fnt(36, True)
            vbb = d.textbbox((0, 0), hc["h_val"], font=val_font_h)
            if (vbb[2] - vbb[0]) > (cw - 64):
                val_font_h = fnt(31, True)
            d.text((cx0 + 30, cy0 + 134), hc["h_val"], font=val_font_h, fill=WHITE)

            # 원정 팀 대형 수치 박스
            draw_rounded(d, (cx0 + 18, cy0 + 210, cx1 - 18, cy0 + 332), 16, CARD_SUB)
            a_lbl = f"[원정] {g['ko_a']}"
            if hc.get("a_tag"):
                atf, _ = fit_font(d, a_lbl, int(cw * 0.50), 26, min_sz=20, bold=True)
                d.text((cx0 + 30, cy0 + 222), a_lbl, font=atf, fill=BLUE)
                draw_text_right(d, cx1 - 30, cy0 + 222, hc["a_tag"], font=fnt(26, True), fill=hc.get("a_tag_col", YELLOW))
            elif hc.get("a_sub"):
                sub_txt_a = f"{sub_pref}{hc['a_sub']}"
                sf_a, sw_a = fit_font(d, sub_txt_a, int(cw * 0.54), 28, min_sz=22, bold=True)
                atf, _ = fit_font(d, a_lbl, max(120, cw - 76 - sw_a), 26, min_sz=19, bold=True)
                d.text((cx0 + 30, cy0 + 222), a_lbl, font=atf, fill=BLUE)
                draw_text_right(d, cx1 - 30, cy0 + 220, sub_txt_a, font=sf_a, fill=sub_col)
            else:
                d.text((cx0 + 30, cy0 + 222), a_lbl, font=fnt(26, True), fill=BLUE)
            val_font_a = fnt(36, True)
            vbb2 = d.textbbox((0, 0), hc["a_val"], font=val_font_a)
            if (vbb2[2] - vbb2[0]) > (cw - 68):
                val_font_a = fnt(31, True)
            d.text((cx0 + 34, cy0 + 268), hc["a_val"], font=val_font_a, fill=WHITE)

        # 하단 보조 영역 (y=742 ~ 1002): 좌측 시장 vs AI 승률 바 / 우측 핵심 체크 변수 (대형 폰트!)
        draw_rounded(d, (44, 742, 1236, 1002), 22, CARD_DARK, outline=CARD_BORDER, width=2)
        d.text((76, 760), "시장 기대 승률 (Shin) vs AI 모델 승률", font=fnt(30, True), fill=WHITE)

        bx0, bx1 = 76, 1204
        bw_tot = bx1 - bx0
        d.text((bx0, 810), f"시장   홈 {g['shin_h']:.1f}%" + (f" · 무 {g['shin_d']:.1f}%" if not is_nba else "") + f" · 원정 {g['shin_a']:.1f}%", font=fnt(28, True), fill=SUB_TXT)
        w_sh = int(bw_tot * g["shin_h"] / 100.0)
        w_sa = int(bw_tot * g["shin_a"] / 100.0)
        draw_rounded(d, (bx0, 850, bx1, 882), 10, (51, 65, 85))
        draw_rounded(d, (bx0, 850, max(bx0 + 16, bx0 + w_sh), 882), 10, (16, 185, 129))
        draw_rounded(d, (min(bx1 - 16, bx1 - w_sa), 850, bx1, 882), 10, (59, 130, 246))

        d.text((bx0, 902), f"AI      홈 {g['mod_h']:.1f}%" + (f" · 무 {g['mod_d']:.1f}%" if not is_nba else "") + f" · 원정 {g['mod_a']:.1f}%", font=fnt(28, True), fill=YELLOW)
        w_mh = int(bw_tot * g["mod_h"] / 100.0)
        w_ma = int(bw_tot * g["mod_a"] / 100.0)
        draw_rounded(d, (bx0, 942, bx1, 974), 10, (51, 65, 85))
        draw_rounded(d, (bx0, 942, max(bx0 + 16, bx0 + w_mh), 974), 10, EMERALD)
        draw_rounded(d, (min(bx1 - 16, bx1 - w_ma), 942, bx1, 974), 10, BLUE)

        # 우측 핵심 변수 체크 박스 (큼직한 29px 텍스트!)
        draw_rounded(d, (1260, 742, W - 44, 1002), 22, CARD_DARK, outline=CARD_BORDER, width=2)
        d.text((1292, 760), "▲ 경기 핵심 체크 변수", font=fnt(30, True), fill=YELLOW)
        for ci, chip in enumerate(g["risk_chips"]):
            cy_c = 814 + ci * 58
            draw_rounded(d, (1292, cy_c, W - 76, cy_c + 48), 12, CARD_SUB, outline=CARD_BORDER, width=1)
            chip_txt = f"•  {chip}"
            cf_fn, _ = fit_font(d, chip_txt, (W - 76) - 1312 - 16, 28, min_sz=20, bold=True)
            d.text((1312, cy_c + 8), chip_txt, font=cf_fn, fill=WHITE)

        # 푸터
        d.text((44, 1026), "apexjudge.com  |  금전 거래·사행성 무관 · 100% 무료 순수 스포츠 데이터", font=fnt(24, False), fill=MUTED)
        draw_text_right(d, W - 44, 1026, "경기판단 챌린지", font=fnt(26, True), fill=accent)
        im.save(os.path.join(slide_dir, f"slide_{idx+1:02d}.png"))

    # 3. 아웃트로 슬라이드
    out_im = make_gradient_bg(W, H)
    od = ImageDraw.Draw(out_im)
    od.rectangle((0, 0, W, 12), fill=accent)
    draw_rounded(od, (660, 140, 1260, 214), 37, accent_deep)
    draw_text_center(od, W // 2, 156, "APEXJUDGE · 경기판단 챌린지", fnt(34, True), WHITE)
    draw_text_center(od, W // 2, 266, "데이터로 스포츠를 읽는 가장 빠른 방법", fnt(58, True), WHITE)
    outro_sub = "전체 18대 지표 · 30팀 리그 순위 · 결장 브리핑 100% 무료 공개" if is_nba else "전체 18대 지표 · 최근 5G 실전 폼 · 결장 브리핑 100% 무료 공개"
    draw_text_center(od, W // 2, 354, outro_sub, fnt(34, False), SUB_TXT)

    if is_nba:
        feats = [
            ("18대 AI 퀀트 지표", "NBA 18대 핵심 지표 & 30팀 순위\n100% 무료 실시간 갱신", BLUE),
            ("6축 변수 경보", "B2B·4일 3경기 일정 피로\n실시간 결장·로테이션 한눈에 체크", YELLOW),
            ("100% 무료 · 순수 데이터", "금전 거래·사행성 완전 무관\n순수 스포츠 데이터 연구소", EMERALD),
        ]
    else:
        feats = [
            ("18대 AI 퀀트 지표", "유럽 축구 18대 지표 & 리그 데이터\n100% 무료 실시간 갱신", BLUE),
            ("최근 5G · 6축 경보", "거품·불운 반등 팀 판별\n일정 피로·결장 변수 한눈에 체크", YELLOW),
            ("100% 무료 · 순수 데이터", "금전 거래·사행성 완전 무관\n순수 스포츠 데이터 연구소", EMERALD),
        ]
    for i, (ft, fd, col) in enumerate(feats):
        x0 = 150 + i * 560
        draw_rounded(od, (x0, 460, x0 + 500, 690), 22, CARD_DARK, outline=CARD_BORDER, width=2)
        draw_text_center(od, x0 + 250, 502, ft, fnt(34, True), col)
        for li, ln in enumerate(fd.split("\n")):
            draw_text_center(od, x0 + 250, 568 + li * 42, ln, fnt(26, False), WHITE)

    draw_rounded(od, (440, 770, 1480, 910), 28, accent_deep)
    draw_text_center(od, W // 2, 796, "고정 댓글 링크 바로가기  →  apexjudge.com", fnt(42, True), WHITE)
    draw_text_center(od, W // 2, 858, "금전 거래·사행성 무관 · 100% 무료 순수 스포츠 데이터 분석 사이트", fnt(24, False), YELLOW)
    out_im.save(os.path.join(slide_dir, "slide_99_outro.png"))

    return date_label, thumb_path


def _synth_gemini_tts(text, out_mp3, api_key, voice_name="Charon"):
    import base64
    url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash-preview-tts:generateContent?key={api_key}"
    payload = {
        "contents": [{"parts": [{"text": f"명확하고 신뢰감 있는 스포츠 데이터 아나운서 톤으로 자연스럽고 또렷하게 읽어주세요: {text}"}]}],
        "generationConfig": {
            "responseModalities": ["AUDIO"],
            "speechConfig": {"voiceConfig": {"prebuiltVoiceConfig": {"voiceName": voice_name}}},
        },
    }
    req = urllib.request.Request(
        url, data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json"}, method="POST",
    )
    with urllib.request.urlopen(req, timeout=60) as r:
        data = json.loads(r.read().decode("utf-8"))
    parts = data["candidates"][0]["content"]["parts"]
    inline = next(p["inlineData"] for p in parts if "inlineData" in p)
    pcm = base64.b64decode(inline["data"])
    raw_pcm = out_mp3 + ".pcm"
    with open(raw_pcm, "wb") as f:
        f.write(pcm)
    subprocess.run([
        "ffmpeg", "-y", "-loglevel", "error",
        "-f", "s16le", "-ar", "24000", "-ac", "1", "-i", raw_pcm,
        "-ar", "44100", "-ac", "2", "-b:a", "192k", out_mp3,
    ], check=True)
    os.remove(raw_pcm)


async def synth_tts(text, out_mp3, voice="ko-KR-HyunsuMultilingualNeural", rate="+6%"):
    cleaned = tts_clean(text)
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if api_key:
        try:
            _synth_gemini_tts(cleaned, out_mp3, api_key)
            return
        except Exception as e:
            print(f"[Gemini TTS 폴백 -> edge-tts] {e}")
    import edge_tts
    comm = edge_tts.Communicate(cleaned, voice=voice, rate=rate)
    await comm.save(out_mp3)


def get_dur(audio_path):
    r = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", audio_path],
        capture_output=True, text=True, check=True,
    )
    return float(r.stdout.strip())



def render_shorts_graphics(games, sport, date_label, thumb_hook, short_dir, logo_dir):
    """9:16 세로(1080x1920) 전용 유튜브 쇼츠 3장 슬라이드 생성 (쇼츠 UI 안전여백 준수)"""
    SW, SH = 1080, 1920
    is_nba = (sport == "nba")
    accent = ORANGE if is_nba else BLUE
    accent_deep = ORANGE_DEEP if is_nba else BLUE_DEEP
    sport_kr = "NBA" if is_nba else "유럽축구"
    md = date_label[5:].replace("-", "/")
    top = max(games, key=lambda g: g.get("story_priority", 0))

    # --- Short Slide 1: 훅 + 시장 vs AI 시각차 (1080x1920) ---
    s1 = make_gradient_bg(SW, SH)
    d1 = ImageDraw.Draw(s1)
    d1.rectangle((0, 0, SW, 14), fill=accent)

    # 상단 배지
    badge_txt = f"{md} {sport_kr} · AI 이변 경보" if top.get("gap", 0) >= 5.0 else f"{md} {sport_kr} · AI 핵심 분석"
    bf, bw = fit_font(d1, badge_txt, 700, 36, min_sz=26, bold=True)
    bx1 = (SW - (bw + 64)) // 2
    draw_rounded(d1, (bx1, 110, bx1 + bw + 64, 184), 37, accent_deep, outline=accent, width=2)
    draw_text_center(d1, SW // 2, 128, badge_txt, bf, WHITE)

    # 대형 2줄 훅 헤드라인
    fav_s = _short_team(top["fav_name"])
    if top.get("gap", 0) >= 5.0:
        line1 = f"{fav_s} {top['fav_shin']:.0f}%?"
        line2 = f"AI는 {top['fav_mod']:.0f}%로 봤다!"
    elif not is_nba and top.get("r5_story_short"):
        line1 = f"{_short_team(top['ko_h'])} vs {_short_team(top['ko_a'])}"
        line2 = top["r5_story_short"]
    else:
        line1 = f"{_short_team(top['ko_h'])} vs {_short_team(top['ko_a'])}"
        line2 = "AI 데이터 핵심 충돌!"

    f_l1, _ = fit_font(d1, line1, 960, 94, min_sz=58, bold=True)
    f_l2, _ = fit_font(d1, line2, 960, 88, min_sz=52, bold=True)
    draw_text_center(d1, SW // 2, 232, line1, f_l1, WHITE)
    draw_text_center(d1, SW // 2, 346, line2, f_l2, YELLOW)

    # 매치업 바 (로고 + 팀명 + 경기시간)
    draw_rounded(d1, (56, 484, SW - 56, 680), 28, CARD_DARK, outline=CARD_BORDER, width=2)
    lh = get_logo(top.get("logo_h"), logo_dir, f"sh_{sport}_h_{top['ko_h']}")
    la = get_logo(top.get("logo_a"), logo_dir, f"sh_{sport}_a_{top['ko_a']}")
    if lh:
        paste_logo(s1, lh, 134, 582, 92)
    if la:
        paste_logo(s1, la, SW - 134, 582, 92)
    th_f, _ = fit_font(d1, _short_team(top["ko_h"]), 270, 48, min_sz=30, bold=True)
    ta_f, _ = fit_font(d1, _short_team(top["ko_a"]), 270, 48, min_sz=30, bold=True)
    d1.text((208, 536), _short_team(top["ko_h"]), font=th_f, fill=EMERALD)
    d1.text((208, 598), f"HOME · {top.get('rec_h', '')}", font=fnt(24, False), fill=MUTED)
    draw_text_right(d1, SW - 208, 536, _short_team(top["ko_a"]), ta_f, (125, 211, 252))
    draw_text_right(d1, SW - 208, 598, f"AWAY · {top.get('rec_a', '')}", fnt(24, False), MUTED)
    draw_rounded(d1, (SW // 2 - 44, 532, SW // 2 + 44, 588), 14, accent)
    draw_text_center(d1, SW // 2, 542, "VS", fnt(30, True), WHITE)
    draw_text_center(d1, SW // 2, 610, f"{top['time']} KST", fnt(26, True), YELLOW)

    # 시장 vs AI 승률 대형 비교 박스 (상하 2단 - 쇼츠 우측 아이콘 회피)
    draw_rounded(d1, (56, 732, SW - 120, 1020), 30, BLUE_BG, outline=BLUE, width=3)
    draw_rounded(d1, (190, 758, SW - 254, 818), 18, (29, 78, 216))
    draw_text_center(d1, (56 + SW - 120) // 2, 770, "시장 기대 승률 (Shin)", fnt(32, True), WHITE)
    draw_text_center(d1, (56 + SW - 120) // 2, 848, f"{top['fav_shin']:.0f}%", fnt(128, True), WHITE)

    # 중앙 화살표 + 격차 배지
    cx_card = (56 + SW - 120) // 2
    gap_txt = f"▼ {top['gap']:.1f}%p 시각 차!" if top.get("gap", 0) >= 3.0 else f"▼ {top['mid_line']}"
    gf, gw = fit_font(d1, gap_txt, 560, 38, min_sz=26, bold=True)
    draw_rounded(d1, (cx_card - (gw + 60) // 2, 1052, cx_card + (gw + 60) // 2, 1128), 38, YELLOW)
    draw_text_center(d1, cx_card, 1068, gap_txt, gf, (15, 23, 42))

    draw_rounded(d1, (56, 1160, SW - 120, 1456), 30, AMBER_BG, outline=AMBER_BORDER, width=3)
    draw_rounded(d1, (190, 1186, SW - 254, 1246), 18, (146, 64, 14))
    draw_text_center(d1, cx_card, 1198, "AI 모델 승률 (18대 지표)", fnt(32, True), WHITE)
    draw_text_center(d1, cx_card, 1276, f"{top['fav_mod']:.0f}%", fnt(128, True), YELLOW)

    # 하단 고정 안내 (쇼츠 하단 오버레이 위쪽 안전여백)
    draw_rounded(d1, (56, 1510, SW - 120, 1600), 22, (14, 23, 42), outline=CARD_BORDER, width=2)
    draw_text_center(d1, cx_card, 1536, "왜 이렇게 갈렸을까? 10초 핵심 데이터 확인!", fnt(32, True), SUB_TXT)
    draw_text_center(d1, SW // 2, 1656, "경기판단 챌린지 · apexjudge.com", fnt(28, True), MUTED)
    s1.save(os.path.join(short_dir, "short_01_hook.png"))

    # --- Short Slide 2: 핵심 3대 지표 세로 3단 카드 + 체크 변수 (1080x1920) ---
    s2 = make_gradient_bg(SW, SH)
    d2 = ImageDraw.Draw(s2)
    d2.rectangle((0, 0, SW, 14), fill=accent)

    draw_rounded(d2, (56, 102, 340, 162), 30, accent_deep)
    draw_text_center(d2, 198, 116, "핵심 데이터 근거", fnt(28, True), WHITE)
    m_hdr = f"{_short_team(top['ko_h'])} vs {_short_team(top['ko_a'])}"
    mhf, _ = fit_font(d2, m_hdr, 580, 44, min_sz=30, bold=True)
    d2.text((366, 108), m_hdr, font=mhf, fill=WHITE)
    draw_text_center(d2, SW // 2, 194, f"★ {top['hero_title']}", fnt(32, True), YELLOW)

    card_x1, card_x2 = 52, SW - 116
    card_y = 258
    card_h = 334
    card_gap = 26
    for c in top["hero_cards"][:3]:
        draw_rounded(d2, (card_x1, card_y, card_x2, card_y + card_h), 24, CARD_DARK, outline=CARD_BORDER, width=2)
        cf_t, _ = fit_font(d2, c["title"], 580, 34, min_sz=24, bold=True)
        d2.text((card_x1 + 26, card_y + 20), c["title"], font=cf_t, fill=WHITE)
        if c.get("badge"):
            bf_c = fnt(24, True)
            bb_c = d2.textbbox((0, 0), c["badge"], font=bf_c)
            bw_c = (bb_c[2] - bb_c[0]) + 32
            draw_pill(d2, card_x2 - bw_c - 22, card_y + 18, c["badge"], bf_c, (17, 29, 52), c.get("badge_col", YELLOW), pad_x=16, pad_y=6, outline=c.get("badge_col", YELLOW))

        sub_prefix = c.get("sub_prefix", "허용 " if is_nba else "")
        raw_sub_col = c.get("sub_col", ROSE if is_nba else SUB_TXT)
        # 모바일 쇼츠 고대비 시인성 강화: 허용은 밝은 코랄레드, 속도는 선명한 밝은 하늘색으로 업스케일
        if sub_prefix.strip() == "허용":
            sub_col = (255, 128, 146)
        elif sub_prefix.strip() == "속도":
            sub_col = (165, 232, 255)
        else:
            sub_col = (226, 232, 240) if raw_sub_col == SUB_TXT else raw_sub_col
        rows = [
            (f"[홈] {top['ko_h']}", c["h_val"], c.get("h_sub", ""), EMERALD, card_y + 84),
            (f"[원정] {top['ko_a']}", c["a_val"], c.get("a_sub", ""), (125, 211, 252), card_y + 204),
        ]
        for lbl, val, sub, lcol, ry in rows:
            draw_rounded(d2, (card_x1 + 20, ry, card_x2 - 20, ry + 108), 16, CARD_SUB)
            lf, lw = fit_font(d2, lbl, 330, 31, min_sz=23, bold=True)
            d2.text((card_x1 + 36, ry + 10), lbl, font=lf, fill=lcol)
            vf, vw = fit_font(d2, val, 420, 42, min_sz=30, bold=True)
            d2.text((card_x1 + 36, ry + 52), val, font=vf, fill=WHITE)
            if sub:
                stxt = f"{sub_prefix}{sub}"
                # 오른쪽 허용/속도 수치를 38px 대형 볼드 + 밝은 색상으로 크게 강조 (세로 중앙 배치)
                sf, _ = fit_font(d2, stxt, (card_x2 - card_x1 - 86) - max(lw, vw) + 12, 38, min_sz=28, bold=True)
                draw_text_right(d2, card_x2 - 34, ry + 32, stxt, sf, sub_col)
        card_y += card_h + card_gap

    # 하단 핵심 체크 변수 박스
    var_y = card_y + 8
    draw_rounded(d2, (card_x1, var_y, card_x2, var_y + 250), 24, (22, 16, 36), outline=ROSE, width=2)
    d2.text((card_x1 + 28, var_y + 20), "▲ 경기 핵심 체크 변수", font=fnt(32, True), fill=YELLOW)
    cy = var_y + 72
    for ch in top["risk_chips"][:3]:
        draw_rounded(d2, (card_x1 + 24, cy, card_x2 - 24, cy + 48), 12, (28, 36, 58))
        chf, _ = fit_font(d2, f"• {ch}", card_x2 - card_x1 - 80, 28, min_sz=21, bold=True)
        d2.text((card_x1 + 40, cy + 9), f"• {ch}", font=chf, fill=WHITE)
        cy += 56

    draw_text_center(d2, SW // 2, 1656, "경기판단 챌린지 · apexjudge.com", fnt(28, True), MUTED)
    s2.save(os.path.join(short_dir, "short_02_data.png"))

    # --- Short Slide 3: 오늘 전체 대진 + 본편 유도 CTA (1080x1920) ---
    s3 = make_gradient_bg(SW, SH)
    d3 = ImageDraw.Draw(s3)
    d3.rectangle((0, 0, SW, 14), fill=accent)

    draw_rounded(d3, (230, 120, SW - 230, 194), 37, accent_deep, outline=accent, width=2)
    draw_text_center(d3, SW // 2, 138, f"{md} {sport_kr} 전체 {len(games)}경기", fnt(34, True), WHITE)
    draw_text_center(d3, SW // 2, 236, "나머지 경기까지 한 번에!", fnt(62, True), WHITE)

    # 오늘 전체 대진 카드 목록
    ly = 350
    row_h = 132 if len(games) <= 4 else 112
    for g in games[:5]:
        draw_rounded(d3, (56, ly, SW - 116, ly + row_h - 14), 22, CARD_DARK, outline=CARD_BORDER, width=2)
        draw_rounded(d3, (78, ly + 22, 206, ly + row_h - 36), 14, accent_deep)
        draw_text_center(d3, 142, ly + (row_h - 46) // 2, g["time"], fnt(28, True), WHITE)
        mt = f"{_short_team(g['ko_h'])}  VS  {_short_team(g['ko_a'])}"
        mtf, _ = fit_font(d3, mt, 430, 34, min_sz=24, bold=True)
        d3.text((228, ly + (row_h - 52) // 2), mt, font=mtf, fill=WHITE)
        tg = g.get("thumb_tag") or f"AI {g['gap']:.0f}%p 차"
        tgf, tgw = fit_font(d3, tg, 220, 24, min_sz=18, bold=True)
        draw_pill(d3, SW - 136 - (tgw + 28), ly + (row_h - 52) // 2, tg, tgf, (20, 30, 52), YELLOW, pad_x=14, pad_y=6, outline=YELLOW)
        ly += row_h

    # 본편 유도 대형 CTA 카드
    cta_y = max(ly + 64, 780) if len(games) <= 3 else max(ly + 36, 1060)
    cx_cta = (56 + SW - 116) // 2
    draw_rounded(d3, (56, cta_y, SW - 116, cta_y + 340), 30, AMBER_BG if is_nba else BLUE_BG, outline=accent, width=3)
    draw_text_center(d3, cx_cta, cta_y + 42, f"전체 {len(games)}경기 상세 본편 영상은?", fnt(42, True), YELLOW)
    draw_rounded(d3, (126, cta_y + 124, SW - 186, cta_y + 214), 45, accent)
    draw_text_center(d3, cx_cta, cta_y + 148, "▼ 아래 관련 영상 링크 클릭!", fnt(38, True), WHITE)
    draw_text_center(d3, cx_cta, cta_y + 252, "전체 18대 지표 · 실시간 결장 브리핑 100% 무료", fnt(28, True), WHITE)
    draw_text_center(d3, cx_cta, cta_y + 294, "apexjudge.com (고정 댓글 바로가기)", fnt(26, False), SUB_TXT)

    draw_text_center(d3, SW // 2, 1656, "금전 거래·사행성 무관 100% 무료 순수 스포츠 데이터", fnt(26, True), MUTED)
    s3.save(os.path.join(short_dir, "short_03_cta.png"))

    # 쇼츠 전용 30초 대본 (3세그먼트)
    if top.get("gap", 0) >= 5.0:
        t1 = (
            f"{format_date_ko(date_label)} {tts_clean(sport_kr)} 최대 시각 차 경기! "
            f"{wa_gwa(tts_clean(top['ko_h']))} {tts_clean(top['ko_a'])}, "
            f"시장은 {tts_clean(top['fav_name'])} 승률을 {top['fav_shin']:.0f}퍼센트로 보지만 "
            f"AI 모델은 {top['fav_mod']:.0f}퍼센트로 {top['gap']:.1f}퍼센트포인트나 다르게 봤습니다."
        )
    else:
        t1 = (
            f"{format_date_ko(date_label)} {tts_clean(sport_kr)} 오늘의 핵심 빅매치! "
            f"{wa_gwa(tts_clean(top['ko_h']))} {tts_clean(top['ko_a'])}, "
            f"AI 18대 지표로 핵심 승부처만 30초 만에 짚어드립니다."
        )

    # 2번 세그먼트: 본편 스크립트의 핵심 2문장(슈팅/폼 + 핵심 변수) 재활용해 13~15초 맞춤
    sents = [s.strip() for s in re.split(r"(?<=[.!?])\s+", top.get("script", "")) if s.strip()]
    if len(sents) >= 5:
        t2 = f"{sents[2]} {sents[-1]}"
    elif len(sents) >= 3:
        t2 = f"{sents[1]} {sents[-1]}"
    else:
        t2 = top.get("script", "")

    t3 = (
        f"오늘 {tts_clean(sport_kr)} 전체 {COUNTS_KO.get(len(games), len(games))} 경기 상세 분석은 "
        f"아래 관련 영상 본편과 고정 댓글 무료 사이트에서 바로 확인해 보세요!"
    )

    # 쇼츠 전용 제목/해시태그
    md_tag = date_label[5:].replace("-", "/")
    sh_title = f"[{md_tag} {sport_kr}] {top['ko_h']} vs {top['ko_a']} | {thumb_hook} #Shorts"
    if len(sh_title) > 95:
        sh_title = f"[{md_tag} {sport_kr}] {top['ko_h']} vs {top['ko_a']} AI 데이터 분석 #Shorts"
    sh_tags = "#Shorts #NBA #NBA분석 #농구분석 #AI분석 #경기판단챌린지" if is_nba else "#Shorts #EPL #해외축구 #축구분석 #AI분석 #경기판단챌린지"
    return [
        ("short_01_hook.png", "sh_01.mp3", t1),
        ("short_02_data.png", "sh_02.mp3", t2),
        ("short_03_cta.png", "sh_03.mp3", t3),
    ], sh_title, sh_tags


async def build_shorts_video(games, sport, date_label, thumb_hook, out_root, work, logo_dir):
    short_dir = os.path.join(work, "shorts_slides")
    sh_aud_dir = os.path.join(work, "shorts_audio")
    sh_clip_dir = os.path.join(work, "shorts_clips")
    for d in (short_dir, sh_aud_dir, sh_clip_dir):
        os.makedirs(d, exist_ok=True)

    sh_segs, sh_title, sh_tags = render_shorts_graphics(games, sport, date_label, thumb_hook, short_dir, logo_dir)
    for _, mp3_name, text in sh_segs:
        await synth_tts(text, os.path.join(sh_aud_dir, mp3_name), rate="+10%")

    concat_txt = os.path.join(sh_clip_dir, "concat.txt")
    total_dur = 0.0
    with open(concat_txt, "w", encoding="utf-8") as cf:
        for idx, (img_name, mp3_name, _) in enumerate(sh_segs):
            img_p = os.path.join(short_dir, img_name)
            aud_p = os.path.join(sh_aud_dir, mp3_name)
            dur = get_dur(aud_p)
            clip_dur = dur + 0.35
            total_dur += clip_dur
            clip_p = os.path.join(sh_clip_dir, f"sh_clip_{idx:02d}.mp4")
            fo = max(0.0, clip_dur - 0.20)
            subprocess.run([
                "ffmpeg", "-y", "-loglevel", "error",
                "-loop", "1", "-framerate", "30", "-t", f"{clip_dur:.3f}", "-i", img_p,
                "-i", aud_p,
                "-vf", f"scale=1080:1920,fade=t=in:st=0:d=0.20,fade=t=out:st={fo:.2f}:d=0.20,format=yuv420p",
                "-af", "apad=pad_dur=0.35",
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "22", "-r", "30",
                "-c:a", "aac", "-b:a", "192k", "-ar", "44100", "-ac", "2",
                "-t", f"{clip_dur:.3f}", clip_p,
            ], check=True)
            cf.write(f"file '{os.path.abspath(clip_p)}'\n")

    out_shorts = os.path.join(out_root, f"apexjudge_{sport}_{date_label}_shorts.mp4")
    subprocess.run([
        "ffmpeg", "-y", "-loglevel", "error",
        "-f", "concat", "-safe", "0", "-i", concat_txt,
        "-c", "copy", "-movflags", "+faststart", out_shorts,
    ], check=True)
    return out_shorts, total_dur, sh_title, sh_tags


async def build_video(sport, max_games, out_root):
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

    used_closers = set()
    games = [normalize_game(m, sport, i, used_closers=used_closers) for i, m in enumerate(selected)]
    date_label = games[0]["date_full"] or datetime.now(KST).strftime("%Y-%m-%d")
    thumb_hook, title_main, alt_titles = generate_curiosity_titles(games, sport, date_label)
    date_label, thumb_path = render_all_graphics(games, sport, out_root, slide_dir, logo_dir, thumb_hook)

    sport_kr = "NBA" if sport == "nba" else "유럽 축구"
    focus_kr = "18대 지표와 30팀 리그 순위" if sport == "nba" else "최근 5경기 실전 경기력과 6축 변수"

    script_dir = os.path.dirname(os.path.abspath(__file__))
    dev_intro_path = os.path.join(script_dir, "dev_intro.mp3")
    has_dev_intro = os.path.exists(dev_intro_path)

    segments = []
    if has_dev_intro:
        segments.append(("slide_00_dev.png", dev_intro_path, None))
        intro_tts = f"{format_date_ko(date_label)} {tts_clean(sport_kr)} 핵심 {COUNTS_KO.get(len(games), len(games))} 경기, {focus_kr} 위주로 핵심만 빠르게 짚어드리겠습니다."
    else:
        intro_tts = f"안녕하세요, 경기판단 챌린지입니다. {format_date_ko(date_label)} {tts_clean(sport_kr)} 핵심 {COUNTS_KO.get(len(games), len(games))} 경기, {focus_kr} 위주로 핵심만 짚어드립니다."
    segments.append(("slide_00_intro.png", "seg_00.mp3", intro_tts))
    for i, g in enumerate(games):
        segments.append((f"slide_{i+1:02d}.png", f"seg_{i+1:02d}.mp3", f"{ORDINALS_KO[i] if i < len(ORDINALS_KO) else str(i+1) + '번째'} 경기, " + g["script"]))
    segments.append((
        "slide_99_outro.png", "seg_99.mp3",
        "오늘 다룬 경기의 전체 18대 지표와 실시간 결장 브리핑은 경기판단 챌린지 웹사이트에서 100퍼센트 무료로 확인하실 수 있습니다. 고정 댓글 링크에서 바로 확인해 보세요. 감사합니다."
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
            clip_dur = dur + 0.55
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
            fo = max(0.0, clip_dur - 0.30)
            subprocess.run([
                "ffmpeg", "-y", "-loglevel", "error",
                "-loop", "1", "-framerate", "30", "-t", f"{clip_dur:.3f}", "-i", img_p,
                "-i", aud_p,
                "-vf", f"scale=1920:1080,fade=t=in:st=0:d=0.30,fade=t=out:st={fo:.2f}:d=0.30,format=yuv420p",
                "-af", "apad=pad_dur=0.55",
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

    out_shorts, sh_dur, sh_title, sh_tags = await build_shorts_video(
        games, sport, date_label, thumb_hook, out_root, work, logo_dir
    )

    upload_txt = os.path.join(out_root, f"apexjudge_{sport}_{date_label}_youtube_upload.txt")
    with open(upload_txt, "w", encoding="utf-8") as uf:
        uf.write(f"[유튜브 추천 제목 (메인)]\n{title_main}\n\n")
        uf.write("[대안 제목 후보]\n")
        for ai, at in enumerate(alt_titles, 1):
            uf.write(f"{ai}. {at}\n")
        uf.write("\n[유튜브 설명란 (그대로 복사 붙여넣기)]\n")
        uf.write("데이터로 스포츠를 읽는 경기판단 챌린지(ApexJudge)입니다.\n")
        uf.write(f"{date_label} {sport_kr} 주요 {COUNTS_KO.get(len(games), len(games))} 경기를 {focus_kr} 중심으로 핵심만 정리했습니다.\n\n")
        uf.write("▶ 무료 전체 18대 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write("▶ 100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터 연구소\n")
        uf.write("▶ 네이버 블로그(The라운드): https://blog.naver.com/apexjudge\n\n")
        uf.write("[타임라인]\n" + "\n".join(chapters) + "\n\n")
        uf.write("※ 본 영상은 스포츠 경기 데이터 분석 및 관전 정보 제공을 목적으로 합니다.\n")
        uf.write(f"#{sport_kr.replace(' ', '')} #스포츠데이터 #AI분석 #경기판단챌린지 #ApexJudge\n\n")
        uf.write("[고정 댓글]\n")
        if sport == "nba":
            uf.write("오늘 다룬 경기들의 전체 18대 AI 퀀트 지표와 30팀 리그 순위·실시간 결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        else:
            uf.write("오늘 다룬 경기들의 전체 18대 AI 퀀트 지표와 최근 5경기 실전 데이터·결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")
        uf.write("※ 경기판단 챌린지는 금전 거래나 사행성과 전혀 무관한 100% 무료 순수 AI 스포츠 데이터 분석 사이트입니다.\n\n")
        uf.write("============================================================\n")
        uf.write(f"[쇼츠(Shorts) 전용 업로드 정보 · 세로 9:16 · 약 {sh_dur:.0f}초]\n")
        uf.write("============================================================\n")
        uf.write(f"[쇼츠 제목]\n{sh_title}\n\n")
        uf.write("[쇼츠 설명란]\n")
        uf.write(f"{date_label} {sport_kr} 오늘의 핵심 빅매치 30초 AI 데이터 요약입니다.\n")
        uf.write(f"전체 {COUNTS_KO.get(len(games), len(games))} 경기 상세 분석은 관련 영상(본편)에서 확인하세요!\n")
        uf.write("▶ 무료 전체 18대 지표 & 실시간 결장 브리핑: https://apexjudge.com\n")
        uf.write(f"{sh_tags}\n\n")
        uf.write("[쇼츠 고정 댓글]\n")
        uf.write("전체 경기 18대 AI 지표와 실시간 결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
        uf.write("👉 https://apexjudge.com\n")

    print("완료!", out_mp4, out_shorts, thumb_path, upload_txt)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sport", choices=["nba", "soccer"], default="nba")
    ap.add_argument("--max-games", type=int, default=5)
    ap.add_argument("--out-dir", default="yt_output")
    args = ap.parse_args()
    asyncio.run(build_video(args.sport, args.max_games, args.out_dir))


if __name__ == "__main__":
    main()
