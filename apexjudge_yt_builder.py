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

from PIL import Image, ImageDraw, ImageFont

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


def wa_gwa(word):
    return f"{word}과" if has_batchim(word) else f"{word}와"


def i_ga(word):
    return f"{word}이" if has_batchim(word) else f"{word}가"


def eun_neun(word):
    return f"{word}은" if has_batchim(word) else f"{word}는"


def tts_clean(text):
    t = str(text or "")
    t = re.sub(r"\bUtd\b", "유나이티드", t, flags=re.I)
    t = re.sub(r"\bFC\b", "", t, flags=re.I)
    t = t.replace("NBA", "엔비에이").replace("EPL", "이피엘").replace("UCL", "챔피언스리그")
    t = t.replace("xG", "기대득점").replace("xPTS", "기대승점").replace("PSxG", "골키퍼 선방 마진")
    t = t.replace("eFG%", "실효 야투율").replace("3P%", "3점 성공률").replace("OPP", "상대 허용")
    t = t.replace("%p", "퍼센트포인트").replace("%", "퍼센트")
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
    p = os.path.join(cache_dir, f"{re.sub(r'[^a-zA-Z0-9_-]', '_', str(key))}.png")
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
        first_ms = upcoming[0]["_utcMs"]
        pool = [m for m in upcoming if m["_utcMs"] - first_ms <= 48 * 3600 * 1000]
        big5 = ("Premier League", "La Liga", "Bundesliga", "Serie A", "Ligue 1", "UCL", "Champions")
        def score_match(m):
            lg = str(m.get("league", ""))
            is_big = 2 if any(k.lower() in lg.lower() for k in big5) else 0
            r5 = m.get("recent_5g") or {}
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


def normalize_game(m, sport, idx=0):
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

        # 3문장 스토리 나레이션 (단조로운 숫자 낭독 폐지!)
        if gap >= 5.0:
            s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시장은 {tts_clean(fav_name)} {fav_shin:.0f}퍼센트를 보지만 AI 모델은 {fav_mod:.0f}퍼센트로 {gap:.1f}퍼센트포인트 차이를 뒀습니다."
        elif abs(shin_h - shin_a) <= 10.0:
            s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시장과 AI 모두 승부를 쉽게 못 가르는 팽팽한 접전입니다."
        else:
            s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 순효율 마진에서 {tts_clean(ko_h if net_h >= net_a else ko_a)} 쪽 체급 우위가 뚜렷한 매치업입니다."

        # 문장 2: 18대 지표 슈팅 공수 & 순위 스토리
        if tp_h and opp_tp_a and rk_h.get("tp_pct") and rk_a.get("opp_tp_pct"):
            s2 = f"리그 30팀 순위로 보면 {tts_clean(ko_h)}의 3점 성공률이 {rk_h['tp_pct']}위, {tts_clean(ko_a)}의 상대 3점 허용이 {rk_a['opp_tp_pct']}위라 외곽 슛 대결이 핵심입니다."
        elif rk_h.get("netrtg") and rk_a.get("netrtg"):
            s2 = f"30팀 순효율 순위에서 {tts_clean(ko_h)} {rk_h['netrtg']}위 대 {tts_clean(ko_a)} {rk_a['netrtg']}위로, 슈팅 효율과 수비 억지력에서 승부가 갈립니다."
        else:
            s2 = f"경기당 실측 속도가 {pace_h:.1f} 대 {pace_a:.1f}이며 예상 총점 라인은 {m.get('total_line', '-')}점으로 형성돼 있습니다."

        # 문장 3: 경기별 고유 변수 1가지
        if fat:
            s3 = f"무엇보다 {tts_clean(fat_str)} 일정이 걸려 있어 후반 체력 저하와 4쿼터 수비 집중력을 꼭 체크해야 합니다."
        elif len(inj_h) + len(inj_a) >= 4:
            s3 = f"홈 {len(inj_h)}명, 원정 {len(inj_a)}명의 결장 변수가 커서 경기 직전 최종 라인업 확인이 필수입니다."
        else:
            s3 = f"양 팀 정상 휴식에 결장 변수도 크지 않아 시즌 슈팅 효율과 외곽 수비력대로 흘러갈 가능성이 높습니다."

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
            "script": f"{s1} {s2} {s3}",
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
    psxg_obj = met.get("goalkeeper_psxg") or met.get("psxg") or {}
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

    # 최근 5경기 3대 실전 지표 파싱
    r5 = m.get("recent_5g") or {}
    r5_h = r5.get("home") if isinstance(r5.get("home"), dict) else None
    r5_a = r5.get("away") if isinstance(r5.get("away"), dict) else None
    has_r5 = bool(r5_h and r5_a and r5_h.get("sot") is not None and r5_a.get("sot") is not None)

    luck_h_lbl, luck_h_bg, luck_h_fg = ("실력대로", CARD_SUB, SUB_TXT)
    luck_a_lbl, luck_a_bg, luck_a_fg = ("실력대로", CARD_SUB, SUB_TXT)
    r5_story_short = ""
    r5_story_tts = ""
    r5_priority = 0

    if has_r5:
        sot_h, sota_h = _safe_float(r5_h.get("sot"), 0.0), _safe_float(r5_h.get("sota"), 0.0)
        sot_a, sota_a = _safe_float(r5_a.get("sot"), 0.0), _safe_float(r5_a.get("sota"), 0.0)
        xg5_h, xga5_h = _safe_float(r5_h.get("xg"), 0.0), _safe_float(r5_h.get("xga"), 0.0)
        xg5_a, xga5_a = _safe_float(r5_a.get("xg"), 0.0), _safe_float(r5_a.get("xga"), 0.0)
        pts_h, xpts_h = _safe_float(r5_h.get("pts"), 0.0), _safe_float(r5_h.get("xpts"), 0.0)
        pts_a, xpts_a = _safe_float(r5_a.get("pts"), 0.0), _safe_float(r5_a.get("xpts"), 0.0)

        luck_h_lbl, luck_h_bg, luck_h_fg = _judge_r5_luck(pts_h, xpts_h)
        luck_a_lbl, luck_a_bg, luck_a_fg = _judge_r5_luck(pts_a, xpts_a)

        sot_win = f"{ko_h} 우세" if (sot_h - sota_h) >= (sot_a - sota_a) else f"{ko_a} 우세"
        xg_win = f"{ko_h} 우세" if (xg5_h - xga5_h) >= (xg5_a - xga5_a) else f"{ko_a} 우세"

        # 최근 5G 핵심 스토리 문장 생성
        diff_h = pts_h - xpts_h
        diff_a = pts_a - xpts_a
        if diff_h <= -1.8:
            r5_story_short = f"{ko_h} 5G 불운·반등"
            r5_story_tts = f"최근 5경기 내용을 까보면 {tts_clean(ko_h)}가 실제 승점 {pts_h:.0f}점인데 기대승점은 {xpts_h:.1f}점으로 전형적인 불운 반등 구간에 들어와 있습니다."
            r5_priority = 92
        elif diff_a <= -1.8:
            r5_story_short = f"{ko_a} 5G 불운·반등"
            r5_story_tts = f"최근 5경기 내용을 보면 {tts_clean(ko_a)}가 실제 승점 {pts_a:.0f}점에 비해 기대승점이 {xpts_a:.1f}점으로 높아, 내용 대비 운이 없던 반등 후보입니다."
            r5_priority = 92
        elif diff_h >= 1.8:
            r5_story_short = f"{ko_h} 5G 거품 주의"
            r5_story_tts = f"최근 5경기에서 {tts_clean(ko_h)}는 실제 승점 {pts_h:.0f}점을 챙겼지만 기대승점은 {xpts_h:.1f}점에 그쳐 거품 주의 구간으로 잡혔습니다."
            r5_priority = 90
        elif diff_a >= 1.8:
            r5_story_short = f"{ko_a} 5G 거품 주의"
            r5_story_tts = f"최근 5경기에서 {tts_clean(ko_a)}는 실제 승점 {pts_a:.0f}점으로 잘 나갔지만 기대승점은 {xpts_a:.1f}점에 불과해 거품 주의가 필요합니다."
            r5_priority = 90
        elif abs((xg5_h - xga5_h) - (xg5_a - xga5_a)) >= 0.6:
            dom = ko_h if (xg5_h - xga5_h) > (xg5_a - xga5_a) else ko_a
            dom_sot = sot_h if dom == ko_h else sot_a
            dom_xg = xg5_h if dom == ko_h else xg5_a
            r5_story_short = f"{dom} 5G 경기력 압도"
            r5_story_tts = f"최근 5경기 실전 지표에서는 {tts_clean(dom)}가 경기당 유효슈팅 {dom_sot:.1f}개, 기대득점 {dom_xg:.2f}골로 경기 내용을 확실히 압도하고 있습니다."
            r5_priority = 82
        else:
            r5_story_short = f"5G {xg_win}"
            r5_story_tts = f"최근 5경기 유효슈팅은 {sot_h:.1f}개 대 {sot_a:.1f}개, 기대득실은 {xg5_h:.2f} 대 {xg5_a:.2f}로 두 팀 다 최근 흐름은 실력대로 흘러가고 있습니다."
            r5_priority = 60

        hero_title = "최근 5경기 실전 경기력 (유효슈팅 · 기대득실 · 운/실력 판별)"
        hero_cards = [
            {
                "title": "5G 유효슈팅",
                "h_val": f"공격 {sot_h:.1f}  /  허용 {sota_h:.1f}",
                "a_val": f"공격 {sot_a:.1f}  /  허용 {sota_a:.1f}",
                "badge": sot_win,
                "badge_bg": EMERALD_BG if sot_win.startswith(ko_h) else BLUE_BG,
                "badge_fg": WHITE,
                "badge_border": EMERALD if sot_win.startswith(ko_h) else BLUE,
            },
            {
                "title": "5G 기대득실",
                "h_val": f"득점 {xg5_h:.2f}  /  실점 {xga5_h:.2f}",
                "a_val": f"득점 {xg5_a:.2f}  /  실점 {xga5_a:.2f}",
                "badge": xg_win,
                "badge_bg": EMERALD_BG if xg_win.startswith(ko_h) else BLUE_BG,
                "badge_fg": WHITE,
                "badge_border": EMERALD if xg_win.startswith(ko_h) else BLUE,
            },
            {
                "title": "5G 승점 vs 기대",
                "h_val": f"{pts_h:.0f}점 (기대 {xpts_h:.1f})",
                "a_val": f"{pts_a:.0f}점 (기대 {xpts_a:.1f})",
                "h_tag": luck_h_lbl, "h_tag_col": luck_h_fg,
                "a_tag": luck_a_lbl, "a_tag_col": luck_a_fg,
                "badge": luck_h_lbl if abs(diff_h) >= abs(diff_a) else luck_a_lbl,
                "badge_bg": EMERALD_BG if "반등" in (luck_h_lbl if abs(diff_h) >= abs(diff_a) else luck_a_lbl) else AMBER_BG,
                "badge_fg": WHITE,
                "badge_border": EMERALD if "반등" in (luck_h_lbl if abs(diff_h) >= abs(diff_a) else luck_a_lbl) else AMBER_BORDER,
            },
        ]
    else:
        # 5G 데이터가 없는 컵대회 등일 때는 18대 핵심 지표 3종으로 깔끔 대체
        r5_story_short = f"AI {gap:.1f}%p 괴리" if gap >= 4.0 else f"예상 xG {exp_xg.get('home', '-')}:{exp_xg.get('away', '-')}"
        r5_story_tts = f"오늘 AI 예상 기대득점은 {exp_xg.get('home', 0)} 대 {exp_xg.get('away', 0)}로, 시즌 평균 득점력과 압박 강도 차이가 그대로 반영됐습니다."
        hero_title = "핵심 18대 지표 · 찬스 창출 & 수비 상성"
        hero_cards = [
            {
                "title": "오늘 AI 예상 기대득점 (xG)",
                "h_val": f"{exp_xg.get('home', '-')}골",
                "a_val": f"{exp_xg.get('away', '-')}골",
                "badge": f"2.5오버 {over25}%",
                "badge_bg": BLUE_BG, "badge_fg": BLUE,
            },
            {
                "title": "전방 압박 강도 (PPDA · 낮을수록↑)",
                "h_val": f"{ppda_obj.get('home', '-')}",
                "a_val": f"{ppda_obj.get('away', '-')}",
                "badge": "압박 상성",
                "badge_bg": EMERALD_BG, "badge_fg": EMERALD,
            },
            {
                "title": "역습 노출 & 휴식 시간",
                "h_val": f"{ce_h} · {rest_obj.get('home_hours', '-')}h",
                "a_val": f"{ce_a} · {rest_obj.get('away_hours', '-')}h",
                "badge": vol_badge or "정상 컨디션",
                "badge_bg": RED_BG if vol_badge else CARD_SUB,
                "badge_fg": ROSE if vol_badge else SUB_TXT,
            },
        ]

    # 상단 훅 배지 & 썸네일 태그 결정
    # 일방적 강팀(시장 65%+ 이고 AI도 25%p+ 우세)은 AI 괴리를 과장 강조하지 않고 최근 5G 포인트를 우선 채택
    is_lopsided = (fav_shin >= 65.0 and abs(mod_h - mod_a) >= 25.0)
    if r5_priority >= 90:
        hook_badge = f"★ {r5_story_short} · 5G 내용 반전 체크"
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
        priority = 84
        story_type = "vol"
    else:
        hook_badge = f"● {r5_story_short} · {lg}"
        thumb_tag = r5_story_short
        tag_bg, tag_fg, tag_border = BLUE_BG, WHITE, BLUE
        priority = max(r5_priority, 55)
        story_type = "form"

    # 3문장 스토리 나레이션 (매 경기 다른 문장, 숫자 6개 줄줄 읽기 완전 폐지!)
    if gap >= 5.0 and fav_diff < 0:
        s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시장은 {tts_clean(fav_name)} {fav_shin:.0f}퍼센트 우세를 보지만 AI 모델은 {fav_mod:.0f}퍼센트로 {gap:.1f}퍼센트포인트나 낮춰 잡은 경계 경기입니다."
    elif gap >= 5.0 and fav_diff > 0:
        s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, AI 모델이 시장보다 {tts_clean(fav_name)} 승률을 {gap:.1f}퍼센트포인트 더 높게 평가한 경기입니다."
    elif abs(shin_h - shin_a) <= 12.0:
        s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 시장과 AI 모두 어느 한쪽 손을 쉽게 들지 못하는 팽팽한 승부입니다."
    else:
        s1 = f"{wa_gwa(tts_clean(ko_h))} {tts_clean(ko_a)}, 전력 지표상 {tts_clean(fav_name)} 우위가 예상되지만 최근 경기 내용을 꼭 짚어봐야 하는 매치업입니다."

    s2 = r5_story_tts

    # 문장 3: 경기별 고유 변수 1가지 (복붙 멘트 금지!)
    rh = _safe_float(rest_obj.get("home_hours"), 120.0)
    ra = _safe_float(rest_obj.get("away_hours"), 120.0)
    ps_h = _safe_float(psxg_obj.get("home"), 0.0)
    ps_a = _safe_float(psxg_obj.get("away"), 0.0)
    ov_val = _safe_float(over25, 50.0)

    if vol_badge and vol_reasons:
        s3 = f"여기에 6축 경보에서 {tts_clean(str(vol_reasons[0]))} 변수가 떴으니 경기 전 라인업과 흐름을 꼭 체크하세요."
    elif rh < 78 or ra < 78:
        tired = ko_h if rh < ra else ko_a
        s3 = f"특히 {tts_clean(tired)}의 직전 경기 후 휴식이 짧아 후반 체력 저하가 최대 변수입니다."
    elif abs(ps_h) >= 0.15 or abs(ps_a) >= 0.15:
        gk_t = ko_h if abs(ps_h) >= abs(ps_a) else ko_a
        gk_v = ps_h if abs(ps_h) >= abs(ps_a) else ps_a
        if gk_v > 0:
            s3 = f"또 {tts_clean(gk_t)} 골키퍼의 선방 세이브 마진이 플러스 {gk_v:.2f}골로 뛰어나 실점을 줄이는 변수가 될 수 있습니다."
        else:
            s3 = f"또 {tts_clean(gk_t)} 골키퍼의 선방 마진이 마이너스 {abs(gk_v):.2f}골로 흔들려 슈팅 허용 시 실점 위험이 큽니다."
    elif ce_h == "위험" or ce_a == "위험":
        risk_t = ko_h if ce_h == "위험" else ko_a
        s3 = f"수비 라인이 높은 {tts_clean(risk_t)} 쪽 역습 노출 위험이 잡혀 있어 뒷공간 방어가 승부처입니다."
    elif ov_val >= 58.0:
        s3 = f"AI 모델은 2.5골 오버 확률을 {ov_val:.0f}퍼센트로 보고 있어 다득점 공방전 양상이 유력합니다."
    elif ov_val <= 42.0:
        s3 = f"AI 모델이 2.5골 언더 흐름을 강하게 보고 있어 한 골 싸움의 팽팽한 양상이 예상됩니다."
    else:
        s3 = f"두 팀 모두 휴식 여유가 충분한 만큼 최근 5경기 슈팅 효율과 찬스 결정력이 승부를 가를 전망입니다."

    risk_chips = []
    if vol_badge:
        risk_chips.append(vol_badge)
    risk_chips.append(f"AI-시장 {gap:.1f}%p 차")
    risk_chips.append(f"2.5오버 {over25}%")
    if ce_h == "위험" or ce_a == "위험":
        risk_chips.append(f"역습 위험({ko_h if ce_h == '위험' else ko_a})")
    else:
        risk_chips.append(f"휴식 {rest_obj.get('home_hours', '-')}h/{rest_obj.get('away_hours', '-')}h")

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
        "story_priority": priority,
        "story_type": story_type,
        "script": f"{s1} {s2} {s3}",
    }


def generate_curiosity_titles(games, sport, date_label):
    """네이버 블로그식 호기심 유발 유튜브 제목 + 썸네일 짧은 훅 문구 자동 생성 (사행성 단어 0%)"""
    top = max(games, key=lambda g: g.get("story_priority", 0))
    n = len(games)
    md = date_label[5:].replace("-", "/")
    sport_kr = "NBA" if sport == "nba" else "유럽 축구"

    if sport == "soccer":
        if top["story_type"] == "gap":
            thumb_hook = f"{top['fav_name']} {top['fav_shin']:.0f}%? AI는 {top['gap']:.0f}%p 낮춰 봤다!"
            title_main = f"{top['fav_name']} {top['fav_shin']:.0f}% 압승? AI는 {top['gap']:.1f}%p 낮춰 봤다… {md} {sport_kr} {n}경기 최근 5G 거품·불운 체크"
        elif top["story_type"] == "luck":
            thumb_hook = f"{top['r5_story_short']}! 최근 5G 내용 반전 체크"
            title_main = f"최근 5경기 내용 까보니 완전히 달랐다… {top['r5_story_short']} 포함 {md} {sport_kr} {n}경기 핵심 데이터"
        else:
            thumb_hook = f"{md} {sport_kr} {n}경기 · 최근 5G 거품·반등 체크"
            title_main = f"순위표만 보면 속는다? 최근 5경기 실전 데이터로 본 {md} {sport_kr} {n}경기 ({top['ko_h']} vs {top['ko_a']} 외)"

        alt1 = f"최근 5경기 유효슈팅·기대승점 까보니… {top['ko_h']} vs {top['ko_a']} 등 {md} {sport_kr} {n}경기 AI 분석"
        alt2 = f"시장은 믿는데 AI는 고개 저은 경기? {md} {sport_kr} 핵심 {n}경기 18대 지표·5G 폼 총정리"
    else:
        if top["story_type"] == "gap":
            thumb_hook = f"{top['fav_name']} {top['fav_shin']:.0f}%? AI {top['gap']:.0f}%p 시각 차!"
            title_main = f"{top['fav_name']} 정말 유리할까? AI가 {top['gap']:.1f}%p 다르게 본 {md} NBA {n}경기 30팀 순위 체크"
        elif top["story_type"] == "fatigue":
            thumb_hook = f"{top['thumb_tag']} 변수! {md} NBA {n}경기 체크"
            title_main = f"{top['thumb_tag']} 겹친 강팀 주의… {md} NBA {n}경기 슈팅·외곽수비 30팀 순위 핵심 정리"
        else:
            thumb_hook = f"{md} NBA {n}경기 · 3점 화력 vs 외곽수비 충돌"
            title_main = f"3점 화력 vs 외곽 수비 정면 충돌! {md} NBA {n}경기 18대 지표·30팀 리그 순위 핵심 분석"

        alt1 = f"30팀 순위로 까보니 확 갈렸다… {top['ko_h']} vs {top['ko_a']} 등 {md} NBA {n}경기 AI 리포트"
        alt2 = f"백투백·결장 변수에 흔들릴 팀은? {md} NBA 핵심 {n}경기 18대 퀀트 지표 총정리"

    return thumb_hook, title_main, [alt1, alt2]


def render_thumbnail_v2(games, sport, date_label, thumb_hook, out_path, logo_dir):
    """고대비 다크 스포츠 방송 스타일 썸네일 (1~5경기 반응형 자동 꽉 참!)"""
    W, H = 1280, 720
    is_nba = (sport == "nba")
    accent = ORANGE if is_nba else BLUE
    accent_deep = ORANGE_DEEP if is_nba else BLUE_DEEP

    img = make_gradient_bg(W, H, (8, 14, 29), (18, 29, 54))
    draw = ImageDraw.Draw(img)

    # 상단 포인트 컬러 바 + 헤더
    draw.rectangle((0, 0, W, 10), fill=accent)
    draw_rounded(draw, (36, 28, 186, 82), 14, accent_deep)
    draw_text_center(draw, 111, 38, date_label[5:], fnt(30, True), WHITE)

    sport_tag = "NBA 18대 지표 · 30팀 순위" if is_nba else "유럽 축구 · 최근 5G 실전 폼"
    draw.text((206, 36), sport_tag, font=fnt(28, True), fill=accent)
    draw_text_right(draw, W - 36, 38, "경기판단 챌린지", fnt(26, True), MUTED)

    # 메인 호기심 훅 타이틀 (크고 강렬한 옐로)
    hook_font = fnt(46, True)
    bb = draw.textbbox((0, 0), thumb_hook, font=hook_font)
    if (bb[2] - bb[0]) > W - 80:
        hook_font = fnt(38, True)
    draw.text((38, 100), thumb_hook, font=hook_font, fill=YELLOW)

    # 경기 카드 반응형 영역 (y=176 ~ y=646 -> 총 470px를 경기 수에 딱 맞게 배분!)
    n = max(1, len(games))
    area_top, area_bot = 178, 646
    area_h = area_bot - area_top
    gap = 18 if n <= 3 else 12
    card_h = int((area_h - gap * (n - 1)) / n)
    card_h = min(card_h, 152)
    total_h = card_h * n + gap * (n - 1)
    start_y = area_top + int((area_h - total_h) / 2)

    team_fs = 38 if n <= 3 else (32 if n == 4 else 28)
    time_fs = 26 if n <= 3 else 22
    tag_fs = 24 if n <= 3 else 20
    logo_sz = 56 if n <= 3 else 42

    for i, g in enumerate(games):
        y0 = start_y + i * (card_h + gap)
        y1 = y0 + card_h
        cy = int((y0 + y1) / 2)
        draw_rounded(draw, (36, y0, W - 36, y1), 18, CARD_DARK, outline=CARD_BORDER, width=2)
        # 왼쪽 컬러 액센트 띠
        draw_rounded(draw, (36, y0, 48, y1), 6, accent)

        # 시간 배지
        draw_rounded(draw, (64, cy - 24, 178, cy + 24), 10, (14, 23, 42), outline=accent, width=2)
        draw_text_center(draw, 121, cy - int(time_fs * 0.65), g["time"], fnt(time_fs, True), accent)

        # 로고 + 팀명 VS 팀명
        lh = get_logo(g.get("logo_h"), logo_dir, f"{sport}_h_{g['ko_h']}")
        la = get_logo(g.get("logo_a"), logo_dir, f"{sport}_a_{g['ko_a']}")
        if lh:
            paste_logo(img, lh, 224, cy, logo_sz)
        tx_h = 264 if lh else 204
        draw.text((tx_h, cy - int(team_fs * 0.68)), g["ko_h"], font=fnt(team_fs, True), fill=WHITE)

        draw_rounded(draw, (515, cy - 20, 577, cy + 20), 10, accent_deep)
        draw_text_center(draw, 546, cy - 15, "VS", fnt(22, True), WHITE)

        if la:
            paste_logo(img, la, 622, cy, logo_sz)
        tx_a = 662 if la else 602
        draw.text((tx_a, cy - int(team_fs * 0.68)), g["ko_a"], font=fnt(team_fs, True), fill=WHITE)

        # 오른쪽 강렬한 핵심 훅 태그
        t_txt = g["thumb_tag"]
        tf = fnt(tag_fs, True)
        tbb = draw.textbbox((0, 0), t_txt, font=tf)
        pw = max(210, (tbb[2] - tbb[0]) + 36)
        ph = 48 if n <= 3 else 40
        px0 = W - 56 - pw
        draw_rounded(draw, (px0, cy - ph // 2, W - 56, cy + ph // 2), 12, g["tag_bg"], outline=g.get("tag_border", g["tag_fg"]), width=2)
        draw_text_center(draw, int((px0 + W - 56) / 2), cy - int(tag_fs * 0.65), t_txt, tf, g["tag_fg"])

    # 하단 고정 바
    draw.rectangle((0, H - 54, W, H), fill=(7, 11, 22))
    draw_text_center(
        draw, W // 2, H - 42,
        "apexjudge.com  ·  18대 AI 퀀트 지표 & 6축 변수 경보 100% 무료 공개",
        fnt(22, True), SUB_TXT,
    )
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
    draw_text_center(dd, W // 2, 646, "오늘 브리핑도 핵심 포인트만 2분 내외로 빠르게 전해드립니다.", fnt(36, False), SUB_TXT)
    draw_rounded(dd, (500, 825, 1420, 905), 40, (14, 23, 42), outline=CARD_BORDER, width=2)
    draw_text_center(dd, W // 2, 846, "100% 무료 · 금전 거래 및 사행성 무관 순수 스포츠 데이터", fnt(28, True), MUTED)
    dev_img.save(os.path.join(slide_dir, "slide_00_dev.png"))

    # 1. 썸네일 + 인트로 슬라이드
    thumb_path = os.path.join(out_dir, f"apexjudge_{sport}_{date_label}_thumb.png")
    render_thumbnail_v2(games, sport, date_label, thumb_hook, thumb_path, logo_dir)
    # 1920x1080 인트로 슬라이드도 썸네일을 선명하게 리사이즈해 일관성 극대화
    intro_im = Image.open(thumb_path).resize((W, H), Image.LANCZOS)
    intro_im.save(os.path.join(slide_dir, "slide_00_intro.png"))

    # 2. 경기별 슬라이드 (모바일 고가독성 대형 폰트 + 최근 5G / 18대 지표 히어로 패널 중심!)
    for idx, g in enumerate(games):
        im = make_gradient_bg(W, H)
        d = ImageDraw.Draw(im)
        d.rectangle((0, 0, W, 10), fill=accent)

        # 최상단 헤더: 종목·순번 + 완화되고 또렷한 훅 배지
        draw_rounded(d, (44, 30, 224, 88), 14, accent_deep)
        draw_text_center(d, 134, 41, f"{sport_kr} {idx+1}/{len(games)}", fnt(30, True), WHITE)
        d.text((244, 41), f"{g['time']} KST · {g['league']}", font=fnt(30, True), fill=SUB_TXT)

        hb_font = fnt(30, True)
        hbb = d.textbbox((0, 0), g["hook_badge"], font=hb_font)
        hbw = (hbb[2] - hbb[0]) + 48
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
            # 카드 상단 제목 + 우세/판정 배지
            d.text((cx0 + 22, cy0 + 18), hc["title"], font=fnt(30, True), fill=WHITE)
            bf = fnt(24, True)
            bbb = d.textbbox((0, 0), hc["badge"], font=bf)
            bw = (bbb[2] - bbb[0]) + 30
            draw_rounded(d, (cx1 - 18 - bw, cy0 + 15, cx1 - 18, cy0 + 57), 12, hc["badge_bg"], outline=hc.get("badge_border", hc["badge_fg"]), width=2)
            draw_text_center(d, int(cx1 - 18 - bw / 2), cy0 + 21, hc["badge"], bf, WHITE)

            # 홈 팀 대형 수치 박스
            draw_rounded(d, (cx0 + 18, cy0 + 74, cx1 - 18, cy0 + 196), 16, CARD_SUB)
            d.text((cx0 + 34, cy0 + 86), f"[홈] {g['ko_h']}", font=fnt(26, True), fill=EMERALD)
            if hc.get("h_tag"):
                draw_text_right(d, cx1 - 34, cy0 + 86, hc["h_tag"], font=fnt(26, True), fill=hc.get("h_tag_col", YELLOW))
            elif hc.get("h_sub"):
                draw_text_right(d, cx1 - 34, cy0 + 86, f"허용 {hc['h_sub']}", font=fnt(23, True), fill=SUB_TXT)
            val_font_h = fnt(36, True)
            vbb = d.textbbox((0, 0), hc["h_val"], font=val_font_h)
            if (vbb[2] - vbb[0]) > (cw - 68):
                val_font_h = fnt(31, True)
            d.text((cx0 + 34, cy0 + 132), hc["h_val"], font=val_font_h, fill=WHITE)

            # 원정 팀 대형 수치 박스
            draw_rounded(d, (cx0 + 18, cy0 + 210, cx1 - 18, cy0 + 332), 16, CARD_SUB)
            d.text((cx0 + 34, cy0 + 222), f"[원정] {g['ko_a']}", font=fnt(26, True), fill=BLUE)
            if hc.get("a_tag"):
                draw_text_right(d, cx1 - 34, cy0 + 222, hc["a_tag"], font=fnt(26, True), fill=hc.get("a_tag_col", YELLOW))
            elif hc.get("a_sub"):
                draw_text_right(d, cx1 - 34, cy0 + 222, f"허용 {hc['a_sub']}", font=fnt(23, True), fill=SUB_TXT)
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
            d.text((1312, cy_c + 7), f"•  {chip}", font=fnt(28, True), fill=WHITE)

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
    draw_text_center(od, W // 2, 354, "전체 18대 지표 · 최근 5G 실전 폼 · 결장 브리핑 100% 무료 공개", fnt(34, False), SUB_TXT)

    feats = [
        ("18대 AI 퀀트 지표", "축구·NBA 18대 지표 & 30팀 순위\n100% 무료 실시간 갱신", BLUE),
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
    api_key = os.environ.get("GEMINI_API_KEY", "").strip()
    if api_key:
        try:
            _synth_gemini_tts(text, out_mp3, api_key)
            return
        except Exception as e:
            print(f"[Gemini TTS 폴백 -> edge-tts] {e}")
    import edge_tts
    comm = edge_tts.Communicate(text, voice=voice, rate=rate)
    await comm.save(out_mp3)


def get_dur(audio_path):
    r = subprocess.run(
        ["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", audio_path],
        capture_output=True, text=True, check=True,
    )
    return float(r.stdout.strip())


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

    games = [normalize_game(m, sport, i) for i, m in enumerate(selected)]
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
        uf.write("오늘 다룬 경기들의 전체 18대 AI 퀀트 지표와 최근 5경기 실전 데이터·결장 브리핑은 아래에서 100% 무료로 보실 수 있습니다!\n")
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
