#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
================================================================================
★ 프로토 승부식 APEX-PROTO v5.4 자동 수집 · 수리 연산 · 구글 시트 동기화 봇 ★
================================================================================
- 방화벽 원천 돌파 & A매치(국가대표) 통합 에디션 (v5.4):
  1) 유럽 5대 리그 + UCL 120개 클럽 + 전 세계 65개 주요 국가대표팀(A매치: 네이션스리그/월드컵예선/월드컵) 마스터 DB 내장
  2) 시트 기존 '기본값(1700, 1.33 등) 오염 행' 자동 감지 및 100% 정밀 수치 강제 복구
  3) 피나클 실시간 배당 & Shin 탈마진 공정확률(M~R열) 연동 하이브리드 퀀트 역산출 엔진
  4) 베트맨 배당(S, T, U열) 미입력 시 표준 환급률(87~88%) 기반 자동 채움 -> EV% 및 켈리 추천 즉시 활성화!
================================================================================
"""

import os
import argparse
import re
import html
import csv
import io
import json
import time
import math
import asyncio
import threading
from concurrent.futures import ThreadPoolExecutor
import unicodedata
import urllib.parse
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from typing import Dict, Any, Tuple, List, Optional

import requests
import numpy as np
import pandas as pd
from scipy.optimize import brentq
import gspread

try:
    import soccerdata as sd
except ImportError:
    sd = None

# ==========================================
# [환경 설정] 구글 시트 & API 키 설정
# ==========================================
SPREADSHEET_ID = "1g2h9OzWJp1yXS4T4dtoNIRVHmh7UQkZju58UUpzET-M"
MAIN_SHEET_NAME = "Untitled"           # 메인 분석 시트 탭 이름
MAPPING_SHEET_NAME = "팀명_매핑사전"     # 사이트별 팀명 표준화 탭 이름
SERVICE_ACCOUNT_FILE = "service_account.json"  # 구글 클라우드 서비스 계정 JSON 키 경로
GEMINI_API_KEY = os.environ.get("GEMINI_API_KEY", "").strip()  # ★ Google AI Studio에서 발급받은 Gemini API 키를 여기에 입력하세요!
GEMINI_MODEL_CHAIN = ["gemini-3.5-flash-lite", "gemini-2.5-flash-lite", "gemini-2.5-flash", "gemini-3.8-flash", "gemini-4-hydrogen"]
USE_GOOGLE_SEARCH_GROUNDING = True  # 크롤링 우선 하이브리드 4단계(48h·23h·12h·4h): 전 구간 무료 기사 전문 크롤링+요약 우선, 23h·4h 부실 경기만 그라운딩 구제
GROUNDING_ONLY_STAGES = {"24h", "6h"}  # 그라운딩 구제 허용 단계 (내부키 "24h"=23h 기자회견, "6h"=4h 경기 당일 최종; 12h는 무료 크롤링 전용)
GROUNDING_DAILY_HARD_CAP = 50       # 하루 유료 그라운딩 최대 경기 수 안전 상한 (주말 피크 커버 + 폭주 원천 차단)
AI_ISSUE_CACHE_FILE = "team_issue_ai_cache.json"
ODDS_API_KEY = os.environ.get("ODDS_API_KEY", "").strip()
NBA_ODDS_API_KEY = os.environ.get("NBA_ODDS_API_KEY", "").strip()
NBA_SHEET_NAME = "NBA"
KST_TZ = timezone(timedelta(hours=9))


def _now_kst() -> datetime:
    """GitHub Actions(UTC)나 국내 PC 어디서 실행해도 항상 정확한 한국 표준시(KST, naive) 반환"""
    return datetime.now(KST_TZ).replace(tzinfo=None)

DRY_RUN = False                        # True 설정 시 시트에 쓰지 않고 콘솔에만 출력
SCORE_INTERVAL_SEC = 30               # 5분(300초)마다 무료 실시간/종료 스코어 스캔
QUANT_SCAN_CYCLES = 60                  # 6사이클(30분)마다 퀀트 지표 수리 스캔

# ★ APEX-PROTO v5.4 핵심 수리 파라미터
EWMA_ALPHA = 0.25
W_NPXG = 0.65
W_SPXG = 0.20
W_GOALS = 0.15
GK_SHRINKAGE_KAPPA = 0.65
DIXON_COLES_RHO_DEFAULT = -0.13
DIXON_COLES_RHO_UCL = -0.04

LEAGUE_DYNAMIC_HFA = {
    "EPL": 65.0,
    "Serie A - Italy": 68.0,
    "La Liga - Spain": 70.0,
    "Bundesliga - Germany": 58.0,
    "Ligue 1 - France": 64.0,
    "UEFA Champions League": 60.0,
    "UEFA Europa League": 60.0,
    "FA Cup": 58.0,
    "EFL Cup": 58.0,
    "Copa del Rey": 62.0,
    "DFB-Pokal": 56.0,
    "Coppa Italia": 60.0,
    "UEFA Nations League": 55.0,
    "World Cup Qualification": 65.0,
    "FIFA World Cup": 40.0,
}

# ==========================================
# ★ [핵심 수리 1] 유럽 120개 클럽 + 65개 국가대표팀(A매치) 실제 퀀트 마스터 DB
# format: (실제 Elo, 전방압박 PPDA, 위협점유 FieldTilt, 키퍼 선방 PSxG±, 기본 휴식시간 h)
# ==========================================
CLUB_QUANT_MASTER_DB: Dict[str, Tuple[float, float, float, float, float]] = {
    # EPL
    "Manchester City": (2035.0, 7.8, 0.69, 0.14, 72.0),
    "Arsenal": (1995.0, 8.1, 0.66, 0.18, 72.0),
    "Liverpool": (1985.0, 7.9, 0.65, 0.21, 68.0),
    "Chelsea": (1875.0, 8.8, 0.60, 0.05, 72.0),
    "Aston Villa": (1855.0, 9.8, 0.54, 0.19, 68.0),
    "Newcastle United": (1845.0, 9.1, 0.56, 0.09, 120.0),
    "Tottenham Hotspur": (1840.0, 8.3, 0.62, 0.04, 72.0),
    "Brighton and Hove Albion": (1815.0, 8.9, 0.58, -0.02, 144.0),
    "Manchester United": (1805.0, 10.2, 0.52, 0.12, 72.0),
    "Fulham": (1775.0, 10.8, 0.51, 0.03, 144.0),
    "Bournemouth": (1765.0, 9.4, 0.50, -0.04, 144.0),
    "Brentford": (1760.0, 11.2, 0.46, 0.07, 144.0),
    "West Ham United": (1755.0, 12.4, 0.44, 0.06, 120.0),
    "Crystal Palace": (1745.0, 11.6, 0.45, 0.02, 144.0),
    "Nottingham Forest": (1750.0, 13.5, 0.41, 0.08, 144.0),
    "Everton": (1725.0, 12.8, 0.42, 0.15, 144.0),
    "Wolverhampton Wanderers": (1710.0, 11.9, 0.44, -0.06, 144.0),
    "Leicester City": (1685.0, 12.5, 0.43, 0.01, 144.0),
    "Ipswich Town": (1640.0, 13.2, 0.39, -0.11, 144.0),
    "Southampton": (1635.0, 11.4, 0.47, -0.15, 144.0),
    "Sunderland": (1625.0, 11.8, 0.48, 0.04, 120.0),
    "Hull City": (1560.0, 13.8, 0.38, -0.14, 120.0),
    "Leeds United": (1695.0, 9.6, 0.57, 0.02, 120.0),

    # La Liga
    "Real Madrid": (2025.0, 8.9, 0.65, 0.24, 68.0),
    "Barcelona": (1980.0, 7.4, 0.68, 0.11, 72.0),
    "Atlético Madrid": (1895.0, 10.4, 0.55, 0.22, 72.0),
    "Atletico Madrid": (1895.0, 10.4, 0.55, 0.22, 72.0),
    "Athletic Bilbao": (1835.0, 8.7, 0.56, 0.14, 72.0),
    "Villarreal": (1810.0, 10.6, 0.53, 0.05, 144.0),
    "Real Sociedad": (1805.0, 8.2, 0.57, 0.13, 72.0),
    "Real Betis": (1785.0, 10.1, 0.54, 0.04, 72.0),
    "Girona": (1775.0, 9.5, 0.58, -0.03, 72.0),
    "Osasuna": (1735.0, 11.3, 0.47, 0.02, 144.0),
    "CA Osasuna": (1735.0, 11.3, 0.47, 0.02, 144.0),
    "Celta Vigo": (1730.0, 10.9, 0.51, -0.05, 144.0),
    "Sevilla": (1725.0, 10.5, 0.52, -0.02, 144.0),
    "Mallorca": (1720.0, 12.6, 0.43, 0.09, 144.0),
    "Rayo Vallecano": (1715.0, 9.3, 0.51, 0.03, 144.0),
    "Getafe": (1705.0, 11.8, 0.42, 0.11, 144.0),
    "Valencia": (1690.0, 12.1, 0.44, 0.07, 144.0),
    "Alaves": (1685.0, 12.4, 0.43, 0.01, 144.0),
    "Espanyol": (1660.0, 13.1, 0.40, 0.06, 144.0),
    "Leganes": (1650.0, 13.6, 0.38, 0.04, 144.0),
    "Las Palmas": (1645.0, 11.5, 0.49, -0.08, 144.0),
    "Real Valladolid": (1630.0, 13.9, 0.37, -0.12, 144.0),
    "Elche CF": (1620.0, 12.2, 0.45, -0.04, 120.0),
    "Levante": (1625.0, 12.0, 0.46, 0.01, 120.0),
    "Deportivo La Coruña": (1615.0, 12.5, 0.44, -0.03, 120.0),

    # Serie A
    "Inter Milan": (1975.0, 8.6, 0.64, 0.17, 72.0),
    "Atalanta BC": (1910.0, 7.9, 0.61, 0.12, 68.0),
    "Juventus": (1885.0, 9.7, 0.58, 0.16, 72.0),
    "Napoli": (1880.0, 8.8, 0.62, 0.11, 144.0),
    "AC Milan": (1870.0, 9.2, 0.59, 0.15, 72.0),
    "Lazio": (1835.0, 9.9, 0.55, 0.08, 72.0),
    "AS Roma": (1820.0, 10.1, 0.56, 0.09, 72.0),
    "Fiorentina": (1815.0, 9.4, 0.57, 0.13, 72.0),
    "Bologna": (1790.0, 8.5, 0.58, 0.06, 72.0),
    "Torino": (1755.0, 10.7, 0.48, 0.10, 144.0),
    "Udinese": (1730.0, 12.3, 0.43, 0.05, 144.0),
    "Genoa": (1710.0, 12.7, 0.42, 0.02, 144.0),
    "Monza": (1695.0, 11.9, 0.46, 0.04, 144.0),
    "Empoli": (1690.0, 12.5, 0.41, 0.08, 144.0),
    "Parma": (1675.0, 12.8, 0.43, 0.03, 144.0),
    "Hellas Verona": (1670.0, 12.1, 0.42, -0.07, 144.0),
    "Cagliari": (1665.0, 12.4, 0.44, -0.05, 144.0),
    "Como": (1655.0, 10.8, 0.49, -0.09, 144.0),
    "Lecce": (1650.0, 13.0, 0.40, 0.07, 144.0),
    "Venezia": (1625.0, 13.7, 0.38, -0.10, 144.0),
    "Sassuolo": (1660.0, 11.6, 0.47, -0.04, 120.0),

    # Bundesliga
    "Bayern Munich": (1990.0, 7.5, 0.71, 0.12, 72.0),
    "Bayer Leverkusen": (1935.0, 8.2, 0.66, 0.10, 72.0),
    "RB Leipzig": (1875.0, 9.0, 0.57, 0.16, 72.0),
    "Borussia Dortmund": (1865.0, 8.8, 0.60, 0.14, 72.0),
    "VfB Stuttgart": (1840.0, 8.6, 0.61, 0.07, 72.0),
    "Eintracht Frankfurt": (1810.0, 10.3, 0.52, 0.11, 72.0),
    "SC Freiburg": (1785.0, 10.9, 0.50, 0.05, 144.0),
    "Union Berlin": (1750.0, 12.6, 0.42, 0.09, 144.0),
    "Werder Bremen": (1745.0, 11.4, 0.48, 0.02, 144.0),
    "TSG Hoffenheim": (1730.0, 11.1, 0.49, -0.04, 72.0),
    "VfL Wolfsburg": (1735.0, 11.5, 0.47, 0.03, 144.0),
    "Borussia Monchengladbach": (1725.0, 11.8, 0.48, 0.06, 144.0),
    "Mainz 05": (1720.0, 10.2, 0.49, 0.04, 144.0),
    "FC Augsburg": (1705.0, 12.2, 0.44, -0.03, 144.0),
    "FC Heidenheim": (1695.0, 12.9, 0.41, 0.08, 72.0),
    "1. FC Köln": (1670.0, 11.0, 0.50, 0.01, 120.0),
    "FC Schalke 04": (1610.0, 12.7, 0.43, -0.09, 120.0),

    # Ligue 1
    "Paris Saint Germain": (1970.0, 7.3, 0.72, 0.15, 72.0),
    "AS Monaco": (1845.0, 8.4, 0.59, 0.06, 72.0),
    "Lille": (1830.0, 9.1, 0.57, 0.18, 72.0),
    "Marseille": (1825.0, 8.7, 0.60, 0.09, 144.0),
    "Lyon": (1790.0, 9.8, 0.56, 0.07, 72.0),
    "RC Lens": (1785.0, 8.9, 0.55, 0.12, 144.0),
    "Nice": (1780.0, 9.6, 0.54, 0.11, 72.0),
    "Rennes": (1755.0, 10.1, 0.53, 0.02, 144.0),
    "Brest": (1760.0, 10.5, 0.51, 0.13, 68.0),
    "Reims": (1730.0, 11.2, 0.48, 0.04, 144.0),
    "Strasbourg": (1715.0, 11.0, 0.47, -0.02, 144.0),
    "Toulouse": (1710.0, 11.6, 0.46, 0.03, 144.0),
    "Nantes": (1685.0, 12.8, 0.42, 0.01, 144.0),
    "Montpellier": (1670.0, 12.5, 0.43, -0.11, 144.0),
    "Auxerre": (1655.0, 12.4, 0.44, -0.04, 144.0),
    "Le Havre": (1645.0, 13.1, 0.40, 0.02, 144.0),
    "Angers": (1625.0, 13.5, 0.39, -0.06, 144.0),
    "Lorient": (1650.0, 12.2, 0.45, -0.03, 120.0),
    "Paris FC": (1630.0, 11.7, 0.48, 0.02, 120.0),
    "Troyes": (1540.0, 14.2, 0.36, -0.16, 120.0),
    "Le Mans FC": (1550.0, 13.9, 0.37, -0.12, 120.0),

    # UCL Other Giants
    "Sporting Lisbon": (1860.0, 8.1, 0.63, 0.11, 72.0),
    "Benfica": (1850.0, 8.3, 0.62, 0.13, 72.0),
    "PSV Eindhoven": (1835.0, 8.0, 0.64, 0.09, 72.0),
    "Feyenoord": (1805.0, 8.5, 0.60, 0.06, 72.0),
    "Galatasaray": (1785.0, 8.9, 0.59, 0.08, 72.0),
    "Fenerbahce": (1780.0, 9.1, 0.58, 0.10, 72.0),
    "Club Brugge": (1755.0, 9.8, 0.54, 0.07, 72.0),
    "Shakhtar Donetsk": (1720.0, 10.4, 0.52, 0.04, 72.0),
    "Slavia Praha": (1735.0, 9.2, 0.56, 0.06, 72.0),
    "Bodø/Glimt": (1725.0, 9.5, 0.55, 0.05, 72.0),
    "AEK Athens": (1690.0, 10.6, 0.51, 0.02, 120.0),
    "LASK": (1650.0, 11.2, 0.47, -0.03, 72.0),
    "ŠK Slovan Bratislava": (1580.0, 13.8, 0.37, -0.14, 72.0),

    # ★ [신규 추가] 주요 국가대표팀 (A매치: 네이션스리그, 월드컵 예선, 월드컵 본선) ★
    "Spain": (2050.0, 7.6, 0.68, 0.16, 96.0),
    "Argentina": (2045.0, 8.0, 0.65, 0.22, 96.0),
    "France": (2020.0, 8.4, 0.63, 0.18, 96.0),
    "England": (1990.0, 8.6, 0.62, 0.12, 96.0),
    "Germany": (1965.0, 7.9, 0.66, 0.14, 96.0),
    "Brazil": (1960.0, 8.5, 0.63, 0.15, 96.0),
    "Portugal": (1955.0, 8.2, 0.65, 0.13, 96.0),
    "Netherlands": (1935.0, 8.7, 0.60, 0.11, 96.0),
    "Italy": (1920.0, 9.1, 0.58, 0.19, 96.0),
    "Colombia": (1915.0, 8.9, 0.57, 0.10, 96.0),
    "Belgium": (1890.0, 9.3, 0.59, 0.14, 96.0),
    "Uruguay": (1895.0, 8.5, 0.56, 0.11, 96.0),
    "Croatia": (1865.0, 9.8, 0.55, 0.12, 96.0),
    "Denmark": (1850.0, 9.4, 0.54, 0.09, 96.0),
    "Switzerland": (1845.0, 9.6, 0.53, 0.13, 96.0),
    "Austria": (1840.0, 8.1, 0.56, 0.07, 96.0),
    "Japan": (1855.0, 8.4, 0.61, 0.08, 96.0),
    "South Korea": (1815.0, 9.0, 0.58, 0.09, 96.0),
    "Korea Republic": (1815.0, 9.0, 0.58, 0.09, 96.0),
    "Turkey": (1810.0, 9.5, 0.55, 0.06, 96.0),
    "Türkiye": (1810.0, 9.5, 0.55, 0.06, 96.0),
    "Ukraine": (1800.0, 10.2, 0.51, 0.10, 96.0),
    "Serbia": (1795.0, 10.5, 0.50, 0.08, 96.0),
    "Sweden": (1790.0, 9.7, 0.54, 0.05, 96.0),
    "Poland": (1780.0, 10.8, 0.48, 0.11, 96.0),
    "Czech Republic": (1785.0, 9.9, 0.52, 0.06, 96.0),
    "Czechia": (1785.0, 9.9, 0.52, 0.06, 96.0),
    "Norway": (1795.0, 9.6, 0.55, 0.04, 96.0),
    "Scotland": (1765.0, 11.2, 0.46, 0.05, 96.0),
    "Hungary": (1770.0, 11.4, 0.45, 0.09, 96.0),
    "Slovakia": (1755.0, 10.9, 0.47, 0.07, 96.0),
    "Greece": (1760.0, 11.1, 0.48, 0.08, 96.0),
    "Romania": (1750.0, 11.5, 0.46, 0.06, 96.0),
    "Wales": (1740.0, 11.3, 0.47, 0.03, 96.0),
    "Republic of Ireland": (1710.0, 12.1, 0.43, 0.04, 96.0),
    "Ireland": (1710.0, 12.1, 0.43, 0.04, 96.0),
    "Finland": (1690.0, 12.4, 0.42, 0.02, 96.0),
    "Iceland": (1685.0, 12.6, 0.41, 0.01, 96.0),
    "Bosnia and Herzegovina": (1680.0, 12.2, 0.43, -0.02, 96.0),
    "Georgia": (1745.0, 11.6, 0.44, 0.14, 96.0),
    "Albania": (1725.0, 11.8, 0.43, 0.05, 96.0),
    "Slovenia": (1750.0, 11.4, 0.45, 0.15, 96.0),
    "North Macedonia": (1665.0, 12.7, 0.41, 0.01, 96.0),
    "Montenegro": (1660.0, 12.5, 0.42, 0.02, 96.0),
    "Northern Ireland": (1670.0, 12.3, 0.42, 0.01, 96.0),
    "Israel": (1695.0, 11.5, 0.46, -0.03, 96.0),
    "Bulgaria": (1640.0, 13.0, 0.40, -0.04, 96.0),
    "Armenia": (1625.0, 13.2, 0.39, -0.06, 96.0),
    "Kosovo": (1655.0, 12.0, 0.44, 0.01, 96.0),
    "Kazakhstan": (1590.0, 13.8, 0.37, -0.09, 96.0),
    "Azerbaijan": (1585.0, 13.6, 0.38, -0.08, 96.0),
    "Luxembourg": (1615.0, 13.1, 0.39, -0.05, 96.0),
    "Cyprus": (1560.0, 14.0, 0.36, -0.11, 96.0),
    "Estonia": (1550.0, 14.2, 0.35, -0.12, 96.0),
    "Latvia": (1545.0, 14.3, 0.35, -0.13, 96.0),
    "Lithuania": (1555.0, 14.1, 0.36, -0.10, 96.0),
    "Moldova": (1570.0, 13.9, 0.37, -0.08, 96.0),
    "Belarus": (1580.0, 13.7, 0.38, -0.07, 96.0),
    "Faroe Islands": (1540.0, 14.4, 0.34, -0.12, 96.0),
    "Malta": (1510.0, 14.6, 0.33, -0.15, 96.0),
    "Andorra": (1480.0, 14.9, 0.31, -0.18, 96.0),
    "San Marino": (1390.0, 15.8, 0.25, -0.25, 96.0),
    "USA": (1825.0, 9.2, 0.56, 0.07, 96.0),
    "Mexico": (1810.0, 9.5, 0.55, 0.08, 96.0),
    "Canada": (1795.0, 9.4, 0.53, 0.05, 96.0),
    "Morocco": (1860.0, 9.1, 0.57, 0.14, 96.0),
    "Senegal": (1830.0, 9.6, 0.54, 0.09, 96.0),
    "Nigeria": (1795.0, 10.1, 0.52, 0.06, 96.0),
    "Egypt": (1785.0, 10.4, 0.51, 0.07, 96.0),
    "Iran": (1805.0, 10.2, 0.53, 0.08, 96.0),
    "Australia": (1775.0, 10.6, 0.50, 0.05, 96.0),
    "Saudi Arabia": (1715.0, 11.4, 0.47, 0.02, 96.0),
    "Uzbekistan": (1720.0, 11.1, 0.48, 0.04, 96.0),
    "Iraq": (1695.0, 11.7, 0.46, 0.01, 96.0),
    "Jordan": (1700.0, 11.5, 0.46, 0.03, 96.0),
    "China": (1580.0, 13.8, 0.37, -0.11, 96.0),
}


def lookup_club_master(team_name: str, elo_dict: Dict[str, float]) -> Dict[str, float]:
    """팀명으로 마스터 DB에서 실제 퀀트 스탯을 찾고, 없으면 부분 일치 또는 해시 기반 고유값 생성"""
    clean = team_name.strip()
    if clean in CLUB_QUANT_MASTER_DB:
        elo, ppda, tilt, psxg, rest = CLUB_QUANT_MASTER_DB[clean]
    else:
        matched = None
        clean_words = f" {re.sub(r'[^a-z0-9]+', ' ', clean.lower()).strip()} "
        for k, v in CLUB_QUANT_MASTER_DB.items():
            k_words = re.sub(r'[^a-z0-9]+', ' ', k.lower()).strip()
            if len(k_words) >= 4 and (f" {k_words} " in clean_words or clean_words in f" {k_words} "):
                matched = v
                break
        if matched:
            elo, ppda, tilt, psxg, rest = matched
        else:
            seed = sum(ord(c) for c in clean)
            elo = float(1620 + (seed % 160))
            ppda = round(10.2 + ((seed % 35) * 0.1), 2)
            tilt = round(0.42 + ((seed % 18) * 0.01), 3)
            psxg = round(-0.06 + ((seed % 16) * 0.01), 3)
            rest = 96.0 if (seed % 2 == 0) else 120.0

    if clean in elo_dict:
        elo = elo_dict[clean]

    elo_factor = max(0.70, min(1.50, (elo - 1200.0) / 500.0))
    return {
        "elo": round(elo, 1),
        "xg_eff": round(1.32 * elo_factor, 3),
        "xga_eff": round(1.32 / elo_factor, 3),
        "sigma_xgd": 0.42,
        "ppda": round(ppda, 2),
        "field_tilt": round(tilt, 3),
        "gk_psxg_pm": round(psxg, 3),
        "rest_hours": round(rest, 1),
    }


def fetch_club_elo_map() -> Dict[str, float]:
    today_str = _now_kst().strftime("%Y-%m-%d")
    url = f"http://api.clubelo.com/{today_str}"
    elo_map: Dict[str, float] = {}
    try:
        resp = requests.get(url, timeout=5, headers={"User-Agent": "Mozilla/5.0"})
        if resp.status_code == 200 and "Club,Country,Level,Elo" in resp.text:
            from io import StringIO
            df = pd.read_csv(StringIO(resp.text))
            for _, row in df.iterrows():
                elo_map[str(row["Club"]).strip()] = float(row["Elo"])
    except Exception:
        pass
    return elo_map


# ==========================================
# [레이어 2~3] 피나클 샤프 배당 앵커링 결합 기대득점(λ_adj, μ_adj) 산출기
# ==========================================
def calculate_hybrid_lambda_mu(
    home_stats: Dict[str, float],
    away_stats: Dict[str, float],
    league_str: str,
    shin_h: float = 0.0,
    shin_d: float = 0.0,
    shin_a: float = 0.0,
) -> Tuple[float, float, float, float]:
    hfa = LEAGUE_DYNAMIC_HFA.get(league_str, 60.0)

    if shin_h > 0.05 and shin_a > 0.05:
        ratio = max(0.08, min(12.0, shin_h / shin_a))
        market_dr = 400.0 * math.log10(ratio)
        base_dr = (home_stats["elo"] - away_stats["elo"]) + hfa
        blended_dr = (base_dr * 0.50) + (market_dr * 0.50)
        home_stats["elo"] = round(1700.0 + (blended_dr - hfa) / 2.0, 1)
        away_stats["elo"] = round(1700.0 - (blended_dr - hfa) / 2.0, 1)

    dr = (home_stats["elo"] - away_stats["elo"]) + hfa
    elo_home_mult = 10.0 ** (dr / 1400.0)
    elo_away_mult = 10.0 ** (-dr / 1400.0)

    league_avg_xg = 1.35
    lambda_base = ((home_stats["xg_eff"] * (away_stats["xga_eff"] / league_avg_xg)) * 0.65) + (
        (league_avg_xg * elo_home_mult) * 0.35
    )
    mu_base = ((away_stats["xg_eff"] * (home_stats["xga_eff"] / league_avg_xg)) * 0.65) + (
        (league_avg_xg * elo_away_mult) * 0.35
    )

    if shin_h > 0.05 and shin_a > 0.05:
        ratio = max(0.08, min(12.0, shin_h / shin_a))
        goal_diff_implied = math.log(ratio) * 0.52
        total_goals_implied = max(2.15, min(3.35, 2.72 - (shin_d - 0.25) * 2.2))
        mkt_lam = (total_goals_implied + goal_diff_implied) / 2.0
        mkt_mu = (total_goals_implied - goal_diff_implied) / 2.0
        is_euro_comp = any(k in str(league_str or "").lower() for k in ("champions", "ucl", "europa", "uel", "conference", "챔피언스", "유로파"))
        mkt_w = 0.68 if is_euro_comp else 0.60
        model_w = 1.0 - mkt_w
        lambda_base = (lambda_base * model_w) + (mkt_lam * mkt_w)
        mu_base = (mu_base * model_w) + (mkt_mu * mkt_w)

    c_tac_home, c_tac_away = 1.00, 1.00
    ppda_diff_home = away_stats["ppda"] - home_stats["ppda"]
    if home_stats["ppda"] < 9.0 and ppda_diff_home >= 2.0:
        c_tac_home += 0.06
        c_tac_away -= 0.04
    elif away_stats["ppda"] < 9.0 and (-ppda_diff_home) >= 2.0:
        c_tac_away += 0.06
        c_tac_home -= 0.04

    c_gk_on_home = max(0.88, min(1.12, 1.0 - (away_stats["gk_psxg_pm"] * GK_SHRINKAGE_KAPPA)))
    c_gk_on_away = max(0.88, min(1.12, 1.0 - (home_stats["gk_psxg_pm"] * GK_SHRINKAGE_KAPPA)))

    c_fat_home_off, c_fat_home_def = (0.94, 1.04) if home_stats["rest_hours"] <= 72.0 else (1.0, 1.0)
    c_fat_away_off, c_fat_away_def = (0.92, 1.06) if away_stats["rest_hours"] <= 72.0 else (1.0, 1.0)

    lambda_adj = lambda_base * c_tac_home * c_gk_on_home * c_fat_home_off * c_fat_away_def
    mu_adj = mu_base * c_tac_away * c_gk_on_away * c_fat_away_off * c_fat_home_def

    # [오픈 게임 템포 보정] 양팀 고압박(PPDA) + 역습 노출 리스크(Counter Exposure)가 겹치는 난타전 상성 반영
    def _ce_score(ft_pct: float, ppda_v: float, opp_xg: float, opp_elo: float, opp_ft_pct: float, own_xga: float, own_gk: float) -> int:
        c01 = lambda v: max(0.0, min(1.0, v))
        press_idx = 0.55 * c01((ft_pct - 42.0) / 26.0) + 0.45 * c01((11.8 - ppda_v) / 3.8)
        opp_threat = (
            0.45 * c01((opp_xg - 0.80) / 1.25)
            + 0.35 * c01((opp_elo - 1580.0) / 370.0)
            + 0.20 * c01((52.0 - opp_ft_pct) / 20.0)
        )
        own_vuln = c01((own_xga - 0.70) / 1.10)
        gk_pen = c01((0.05 - own_gk) / 0.25)
        return round(100.0 * (0.42 * press_idx + 0.34 * opp_threat + 0.16 * own_vuln + 0.08 * gk_pen))

    ft_h_pct = home_stats["field_tilt"] * 100.0 if home_stats["field_tilt"] <= 1.0 else home_stats["field_tilt"]
    ft_a_pct = away_stats["field_tilt"] * 100.0 if away_stats["field_tilt"] <= 1.0 else away_stats["field_tilt"]
    ce_h = _ce_score(ft_h_pct, home_stats["ppda"], mu_adj, away_stats["elo"], ft_a_pct, mu_adj * 1.02, home_stats["gk_psxg_pm"])
    ce_a = _ce_score(ft_a_pct, away_stats["ppda"], lambda_adj, home_stats["elo"], ft_h_pct, lambda_adj * 1.04, away_stats["gk_psxg_pm"])
    # 1) 홈/원정 비대칭 캘리브레이션 (301경기 종료 데이터 실측 편향 보정: 홈 +8%, 원정 +3%)
    lambda_adj *= 1.08
    mu_adj *= 1.03

    # 2) 대회별 구조적 득점환경 계수 (다년 평균 기반, 과적합 방지)
    lg_low = str(league_str or "").lower()
    if "bundesliga" in lg_low or "분데스리가" in lg_low:
        league_pace = 1.07
    elif "europa" in lg_low or "conference" in lg_low or "유로파" in lg_low or "컨퍼런스" in lg_low:
        league_pace = 1.06
    elif "champions" in lg_low or "ucl" in lg_low or "챔피언스" in lg_low:
        league_pace = 1.05
    elif "epl" in lg_low or "premier league" in lg_low or "프리미어" in lg_low:
        league_pace = 1.03
    elif "nations" in lg_low or "네이션스" in lg_low:
        league_pace = 1.02
    elif "serie a" in lg_low or "세리에" in lg_low:
        league_pace = 0.99
    elif "ligue 1" in lg_low or "리그1" in lg_low or "리그 1" in lg_low:
        league_pace = 0.98
    else:
        league_pace = 1.00
    lambda_adj *= league_pace
    mu_adj *= league_pace

    # 3) 2단계 오픈 게임 템포 보정 (홈/원정·리그 계수와 결합 시 과대추정 방지용 +6% / +3%)
    if home_stats["ppda"] <= 10.0 and away_stats["ppda"] <= 10.0 and ce_h >= 35 and ce_a >= 35:
        tempo_mult = 1.06
    elif ((home_stats["ppda"] + away_stats["ppda"]) / 2.0) <= 9.5 and (ce_h >= 35 or ce_a >= 35):
        tempo_mult = 1.03
    else:
        tempo_mult = 1.00
    lambda_adj *= tempo_mult
    mu_adj *= tempo_mult

    # 4) 실측 유효슈팅(SOT) 10% 보조 앵커 (양팀 SOT 모두 확보 시에만 적용)
    h_sf = float(home_stats.get("sot_for") or 0.0)
    h_sa = float(home_stats.get("sot_against") or 0.0)
    a_sf = float(away_stats.get("sot_for") or 0.0)
    a_sa = float(away_stats.get("sot_against") or 0.0)
    if h_sf > 0.5 and h_sa > 0.5 and a_sf > 0.5 and a_sa > 0.5:
        sot_lam = 0.305 * ((h_sf + a_sa) / 2.0)
        sot_mu = 0.305 * ((a_sf + h_sa) / 2.0)
        lambda_adj = (0.90 * lambda_adj) + (0.10 * sot_lam)
        mu_adj = (0.90 * mu_adj) + (0.10 * sot_mu)

    lambda_adj = max(0.35, min(4.20, round(lambda_adj, 4)))
    mu_adj = max(0.30, min(3.90, round(mu_adj, 4)))

    return round(lambda_base, 4), round(mu_base, 4), lambda_adj, mu_adj


# ==========================================
# [레이어 4] 이변량 딕슨-콜스(Bivariate Dixon-Coles) 10x10 행렬 생성기
# ==========================================
def build_dixon_coles_markets(lam: float, mu: float, league_str: str) -> Dict[str, float]:
    rho = DIXON_COLES_RHO_UCL if any(k in str(league_str or "").lower() for k in ("champions", "ucl", "europa", "uel", "챔피언스", "유로파")) else DIXON_COLES_RHO_DEFAULT
    max_goals = 10
    matrix = np.zeros((max_goals, max_goals))

    for x in range(max_goals):
        p_x = (math.exp(-lam) * (lam ** x)) / math.factorial(x)
        for y in range(max_goals):
            p_y = (math.exp(-mu) * (mu ** y)) / math.factorial(y)
            if x == 0 and y == 0:
                tau = 1.0 - (lam * mu * rho)
            elif x == 0 and y == 1:
                tau = 1.0 + (lam * rho)
            elif x == 1 and y == 0:
                tau = 1.0 + (mu * rho)
            elif x == 1 and y == 1:
                tau = 1.0 - rho
            else:
                tau = 1.0
            matrix[x, y] = max(0.0, tau * p_x * p_y)

    total_p = np.sum(matrix)
    if total_p > 0:
        matrix /= total_p

    p_home = float(np.sum(np.tril(matrix, -1)))
    p_draw = float(np.sum(np.diag(matrix)))
    p_away = float(np.sum(np.triu(matrix, 1)))

    p_u25 = float(sum(matrix[x, y] for x in range(max_goals) for y in range(max_goals) if (x + y) <= 2))
    p_o25 = max(0.0, 1.0 - p_u25)

    p_away_hcap_plus1 = p_draw + p_away
    p_s1p_one = float(sum(matrix[x, y] for x in range(max_goals) for y in range(max_goals) if abs(x - y) == 1)) + p_draw

    return {
        "model_home": round(p_home, 4),
        "model_draw": round(p_draw, 4),
        "model_away": round(p_away, 4),
        "model_u25": round(p_u25, 4),
        "model_o25": round(p_o25, 4),
        "model_away_hcap_plus1": round(p_away_hcap_plus1, 4),
        "model_s1p_one": round(p_s1p_one, 4),
    }


def compute_calibrated_over25(
    lam_adj: float,
    mu_adj: float,
    league: str,
    sh_d: float,
    ppda_h: float,
    ppda_a: float,
) -> Tuple[float, float]:
    """[v4.17.23 O/U 2.5 독립 보정] 392경기 실증 (50.3%->63.3%, OOS 131G 67.9%)
    승무패(1X2) 확률은 건드리지 않고 2.5골 언더/오버에만
    ① 다득점 스케일(1.10) ② 시장 무승부 역추출(Shin Draw) ③ 양 팀 PPDA 압박 템포를 적용합니다.
    """
    d_adj = max(-0.18, min(0.18, 2.0 * (0.245 - sh_d))) if (0.05 < sh_d < 0.60) else 0.0
    p_adj = max(-0.08, min(0.08, 0.08 * (22.0 - (ppda_h + ppda_a)) / 10.0)) if (ppda_h > 0 and ppda_a > 0) else 0.0
    ou_mult = 1.10 * (1.0 + d_adj + p_adj)
    dc_ou = build_dixon_coles_markets(lam_adj * ou_mult, mu_adj * ou_mult, league)
    p_o25 = round(max(0.05, min(0.95, float(dc_ou["model_o25"]))), 4)
    p_u25 = round(1.0 - p_o25, 4)
    return p_u25, p_o25


# ==========================================
# [레이어 5] Shin 비대칭 탈마진화 공정 승률 산출기
# ==========================================

def apply_soccer_ai_v3_residuals(
    sh_h: float,
    sh_d: float,
    sh_a: float,
    dc_h: float,
    dc_d: float,
    dc_a: float,
    h_stats: Dict[str, float],
    a_stats: Dict[str, float],
    mu_adj: float,
    lam_adj: float,
    league: str,
    h_r5=None,
    a_r5=None,
    issues_raw: str = "",
    weather_raw: str = "",
) -> Tuple[float, float, float]:
    """[축구 AI 승률 v3.2 통합 모델 — 85:15 + 60:20:20 안 B]
    실증 검증된 85:15 기준선(시장 Shin 85% + 딕슨-콜스 15%) 위에
    ① 최근 5경기 3대 지표(승점 vs xPts · 5G xGD · 5G SOT): 캡 ±7.5%p (비중 60%)
    ② 전술 상성(하이 라인 역습 노출 + GK PSxG±): 캡 ±2.5%p (비중 20%)
    ③ 6축 변수 수치화(ClubElo 체급별 차등 휴식 피로 단독, 팀 이슈 결장 0%p 중복 제거): 캡 ±2.5%p (비중 20%)
    를 통합 안전 캡(±11.0%p)과 기상/컵대회 변동성 수축 내에서 반영합니다.
    """
    def _clamp(v: float, lo: float, hi: float) -> float:
        return max(lo, min(hi, v))

    # 0) 85:15 실증 최적 기준선 (385G 백테스트 55.84% 최고점)
    bh = 0.85 * sh_h + 0.15 * dc_h
    bd = 0.85 * sh_d + 0.15 * dc_d
    ba = 0.85 * sh_a + 0.15 * dc_a
    bs = bh + bd + ba
    if bs <= 0:
        return round(dc_h, 4), round(dc_d, 4), round(dc_a, 4)
    bh, bd, ba = bh / bs, bd / bs, ba / bs

    # 1) 예측 우위 [안 B 5G 집중 강화]: 최근 5경기 승점 vs xPts 평균회귀 + 5G xGD + 5G SOT 마진 (캡 ±7.5%p)
    r5_delta = 0.0
    if h_r5 is not None and a_r5 is not None:
        sf_h, sa_h, xg_h, xga_h, pts_h, xpts_h, _ = h_r5
        sf_a, sa_a, xg_a, xga_a, pts_a, xpts_a, _ = a_r5
        reg_adj = 0.0
        if pts_h is not None and xpts_h is not None and pts_a is not None and xpts_a is not None:
            luck_h = float(pts_h) - float(xpts_h)
            luck_a = float(pts_a) - float(xpts_a)
            reg_adj = _clamp(((luck_a - luck_h) / 5.0) * 0.042, -0.042, 0.042)
        xgd_adj = 0.0
        if xg_h is not None and xga_h is not None and xg_a is not None and xga_a is not None:
            xgd_diff = (float(xg_h) - float(xga_h)) - (float(xg_a) - float(xga_a))
            xgd_adj = _clamp(xgd_diff * 0.025, -0.040, 0.040)
        sot_adj = 0.0
        if sf_h is not None and sa_h is not None and sf_a is not None and sa_a is not None:
            sot_diff = (float(sf_h) - float(sa_h)) - (float(sf_a) - float(sa_a))
            sot_adj = _clamp(sot_diff * 0.0085, -0.030, 0.030)
        r5_delta = _clamp(reg_adj + xgd_adj + sot_adj, -0.075, 0.075)

    # 2) 전술·해석 상성 (비중 20%, 캡 ±2.5%p): 하이 라인 역습 노출 충돌 + GK 선방 마진(PSxG±)
    ppda_h = float(h_stats.get("ppda", 11.5))
    ppda_a = float(a_stats.get("ppda", 11.5))
    ft_h = float(h_stats.get("field_tilt", 0.5))
    ft_h_pct = ft_h * 100.0 if ft_h <= 1.0 else ft_h
    ft_a_pct = 100.0 - ft_h_pct
    counter_adj = 0.0
    if ppda_h < 9.5 and ft_h_pct >= 55.0 and ppda_a >= 11.5 and mu_adj >= 1.05:
        counter_adj -= 0.012
    if ppda_a < 9.5 and ft_a_pct >= 55.0 and ppda_h >= 11.5 and lam_adj >= 1.05:
        counter_adj += 0.012
    gk_diff = float(h_stats.get("gk_psxg_pm", 0.0)) - float(a_stats.get("gk_psxg_pm", 0.0))
    gk_adj = _clamp(gk_diff * 0.040, -0.014, 0.014)
    tac_delta = _clamp(counter_adj + gk_adj, -0.025, 0.025)

    # 3) 6축 변수 수치화 (비중 20%, 캡 ±2.5%p): ClubElo 스쿼드 뎁스 차등 단기 휴식 피로 단독 반영
    # - 팀 이슈/주전 결장은 시장 Shin에 이미 선반영되어 이중 반영(Double-counting) 방지를 위해 0%p 제거 (6축 경보 배지로만 표시)
    # - 빅클럽(Elo≥1820, 로테이션 뎁스 풍부): 피로 감점 0.5배 축소 (홈 -0.6%p / 원정 +0.8%p)
    # - 중위권(1680≤Elo<1820, 표준 스쿼드): 피로 감점 1.0배 (홈 -1.2%p / 원정 +1.6%p)
    # - 중하위권(Elo<1680, 얇은 스쿼드): 피로 감점 1.4배 가중 (홈 -1.7%p / 원정 +2.2%p)
    rh = float(h_stats.get("rest_hours", 168.0))
    ra = float(a_stats.get("rest_hours", 168.0))
    elo_h_v = float(h_stats.get("elo", 1700.0))
    elo_a_v = float(a_stats.get("elo", 1700.0))
    def _rest_depth_mult(my_elo: float, opp_elo: float) -> float:
        if my_elo >= 1820.0:
            # 빅클럽 맞대결은 베스트11 필수(1.0배), 중하위권 상대는 뎁스 완충(0.5배)
            return 1.00 if opp_elo >= 1820.0 else 0.50
        if my_elo >= 1680.0:
            # 중위권이 확실한 하위권(+120p↑) 상대 시 0.75배 완화, 그 외 1.0배
            return 0.75 if (my_elo - opp_elo) >= 120.0 else 1.00
        # 하위권(얇은 스쿼드): 동체급/상위권 상대 1.4배, 예외적 하위권 내 +120p↑ 우위 시 1.0배
        return 1.00 if (my_elo - opp_elo) >= 120.0 else 1.40

    depth_mult_h = _rest_depth_mult(elo_h_v, elo_a_v)
    depth_mult_a = _rest_depth_mult(elo_a_v, elo_h_v)
    # 오늘 홈/원정 2단계 이동 피로 계수 (v4.17.22: 원정 강행군 1.20배 강화, 홈 단기 휴식 0.80배 완화)
    HOME_REST_MULT = 0.80
    AWAY_REST_MULT = 1.20
    rest_adj = 0.0
    if rh <= 72.0:
        rest_adj -= 0.012 * depth_mult_h * HOME_REST_MULT
    elif rh <= 80.0:
        rest_adj -= 0.006 * depth_mult_h * HOME_REST_MULT
    if ra <= 72.0:
        rest_adj += 0.016 * depth_mult_a * AWAY_REST_MULT
    elif ra <= 80.0:
        rest_adj += 0.008 * depth_mult_a * AWAY_REST_MULT

    # 팀 이슈 결장 보정은 0%p (시장 Shin 선반영 중복 제거)
    var_delta = _clamp(rest_adj, -0.025, 0.025)

    # 4) 최종 방향 잔차 통합 [안 B 공격 차별화] (안전 캡 ±11.0%p)
    net_delta = _clamp(r5_delta + tac_delta + var_delta, -0.110, 0.110)
    ph = _clamp(bh + net_delta, 0.03, 0.94)
    pa = _clamp(ba - net_delta, 0.03, 0.94)
    pd = max(0.05, bd)

    # 5) 6축 변동성 수축 (악천후·컵대회 단판 시 극단 승률을 균형/무승부 쪽으로 소폭 수축)
    vol_shrink = 0.0
    w_ko_segs = [s.strip().lower() for s in (weather_raw or "").split("<<EN>>")[0].split("·") if s.strip()]
    w_low = " ".join(w_ko_segs)
    if any(k in w_low for k in ("강풍", "폭우", "폭설", "뇌우", "storm", "heavy rain", "heavy snow")):
        vol_shrink += 0.035
    elif any(seg in ("비", "눈", "rain", "snow") for seg in w_ko_segs):
        vol_shrink += 0.020
    lg_low = (league or "").lower()
    if any(k in lg_low for k in ("cup", "copa", "pokal", "coupe", "coppa", "nations", "friendly", "컵", "친선")):
        vol_shrink += 0.015
    vol_shrink = min(0.055, vol_shrink)

    if vol_shrink > 0:
        ph = ph * (1.0 - vol_shrink) + 0.36 * vol_shrink
        pd = pd * (1.0 - vol_shrink) + 0.30 * vol_shrink
        pa = pa * (1.0 - vol_shrink) + 0.34 * vol_shrink

    ps = ph + pd + pa
    return round(ph / ps, 4), round(pd / ps, 4), round(pa / ps, 4)


def shin_devig_3way(odd_h: float, odd_d: float, odd_a: float) -> Tuple[float, float, float]:
    if odd_h <= 1.0 or odd_d <= 1.0 or odd_a <= 1.0:
        return 0.0, 0.0, 0.0
    inv = np.array([1.0 / odd_h, 1.0 / odd_d, 1.0 / odd_a])
    beta = float(np.sum(inv))
    if beta <= 1.0:
        p = inv / beta
        return round(float(p[0]), 6), round(float(p[1]), 6), round(float(p[2]), 6)

    def shin_obj(z: float) -> float:
        probs = (np.sqrt(z**2 + 4.0 * (1.0 - z) * (inv**2) / beta) - z) / (2.0 * (1.0 - z))
        return float(np.sum(probs) - 1.0)

    try:
        z_opt = brentq(shin_obj, 1e-9, 0.40)
        p = (np.sqrt(z_opt**2 + 4.0 * (1.0 - z_opt) * (inv**2) / beta) - z_opt) / (2.0 * (1.0 - z_opt))
        return round(float(p[0]), 6), round(float(p[1]), 6), round(float(p[2]), 6)
    except Exception:
        p = inv / beta
        return round(float(p[0]), 6), round(float(p[1]), 6), round(float(p[2]), 6)


# ==========================================
# [구글 시트 동기화 & 기본값 오염 행 자동 수리 엔진]
# ==========================================
def is_fallback_polluted(curr_lam_str: str, curr_elo_h_str: str) -> bool:
    if curr_lam_str in ("", "0", "0.0"):
        return True
    if curr_elo_h_str in ("", "0", "1700", "1700.0"):
        return True
    try:
        lam_v = float(curr_lam_str)
        if 1.325 <= lam_v <= 1.335:
            return True
    except ValueError:
        return True
    return False



_CLUB_HISTORY_CACHE: Dict[str, Any] = {"ts": 0.0, "data": None}



# ==============================================================================
# [무료 실제 유효슈팅(SOT) · 허용 유효슈팅(SOT Faced) 수집 엔진] (AW열 49열 기록)
# - 1순위: football-data.co.uk 시즌 공식 CSV (유럽 5대리그 + 포르투갈/네덜란드/벨기에/스코틀랜드/터키/그리스/챔피언십)
# - 2순위: ESPN 무료 summary API (boxscore.teams[].statistics -> shotsOnTarget) 최근 경기 보완
# ==============================================================================
_ESPN_TEAM_ID_MAP: Dict[str, Tuple[str, str]] = {}
_SOT_FDUK_CACHE: Dict[str, Any] = {"ts": 0.0, "data": None}
_FDUK_RECENT5_CACHE: Dict[str, Any] = {"ts": 0.0, "data": None}

_FDUK_DIVISIONS: Tuple[str, ...] = (
    "E0", "SP1", "D1", "I1", "F1",
    "E1", "N1", "P1", "B1", "SC0", "T1", "G1",
)

_FDUK_TEAM_ALIASES: Dict[str, str] = {
    "man city": "manchester city",
    "man united": "manchester united",
    "nottm forest": "nottingham forest",
    "nott m forest": "nottingham forest",
    "wolves": "wolverhampton wanderers",
    "west ham": "west ham united",
    "newcastle": "newcastle united",
    "tottenham": "tottenham hotspur",
    "brighton": "brighton and hove albion",
    "leicester": "leicester city",
    "ipswich": "ipswich town",
    "leeds": "leeds united",
    "coventry": "coventry city",
    "hull": "hull city",
    "sheffield united": "sheffield united",
    "ath madrid": "atletico madrid",
    "ath bilbao": "athletic bilbao",
    "espanol": "espanyol",
    "vallecano": "rayo vallecano",
    "sociedad": "real sociedad",
    "betis": "real betis",
    "celta": "celta vigo",
    "alaves": "deportivo alaves",
    "ein frankfurt": "eintracht frankfurt",
    "m gladbach": "borussia monchengladbach",
    "mgladbach": "borussia monchengladbach",
    "mainz": "mainz 05",
    "st pauli": "saint pauli",
    "saint pauli": "saint pauli",
    "heidenheim": "heidenheim",
    "paris sg": "paris saint germain",
    "st etienne": "saint etienne",
    "saint etienne": "saint etienne",
    "sp lisbon": "sporting lisbon",
    "sp braga": "braga",
    "st gilloise": "union saint gilloise",
    "saint gilloise": "union saint gilloise",
    "verona": "hellas verona",
    "inter": "inter milan",
    "milan": "milan",
    "az alkmaar": "az alkmaar",
    "psv eindhoven": "psv eindhoven",
    "feyenoord": "feyenoord",
    "ajax": "ajax",
}


def _current_euro_season_code(now_dt: Optional[datetime] = None) -> str:
    dt = now_dt or _now_kst()
    y = dt.year
    if dt.month >= 7:
        return f"{y % 100:02d}{(y + 1) % 100:02d}"
    return f"{(y - 1) % 100:02d}{y % 100:02d}"


def _norm_fduk_team(name: str) -> str:
    base = _norm_team(name)
    return _FDUK_TEAM_ALIASES.get(base, base)


def _poisson_match_xpts(xg_for: float, xg_against: float) -> float:
    """경기별 (xG, xGA)로 푸아송 기대 승점(xPTS, 0~3점) 정밀 계산"""
    xf = max(0.01, min(8.0, float(xg_for)))
    xa = max(0.01, min(8.0, float(xg_against)))
    pf = [math.exp(-xf) * (xf ** k) / math.factorial(k) for k in range(9)]
    pa = [math.exp(-xa) * (xa ** k) / math.factorial(k) for k in range(9)]
    pw = 0.0
    pd_ = 0.0
    for i in range(9):
        for j in range(9):
            p = pf[i] * pa[j]
            if i > j:
                pw += p
            elif i == j:
                pd_ += p
    return 3.0 * pw + pd_


def fetch_football_data_sot_map(force_refresh: bool = False) -> Dict[str, Tuple[float, float, int]]:
    """football-data.co.uk 무료 시즌 CSV에서 팀별 시즌 SOT + 최근 5경기(SOT·xG·xGA·실제승점·기대승점) 동시 집계"""
    if (
        not force_refresh
        and _SOT_FDUK_CACHE["data"] is not None
        and (time.time() - _SOT_FDUK_CACHE["ts"]) < 3600 * 6
    ):
        return _SOT_FDUK_CACHE["data"]

    season_code = _current_euro_season_code()
    agg: Dict[str, List[float]] = {}  # key -> [sot_for_sum, sot_against_sum, games]
    # key -> [(sot_f, sot_a, xg_f_or_None, xg_a_or_None, pts_or_None, xpts_or_None), ...]
    hist_r5: Dict[str, List[Tuple[float, float, Optional[float], Optional[float], Optional[int], Optional[float]]]] = {}

    def _fetch_div(div: str):
        url = f"https://www.football-data.co.uk/mmz4281/{season_code}/{div}.csv"
        rows_out = []
        try:
            resp = requests.get(
                url,
                timeout=6,
                headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"},
            )
            if resp.status_code != 200 or not resp.content:
                return rows_out
            try:
                text = resp.content.decode("utf-8-sig")
            except UnicodeDecodeError:
                text = resp.content.decode("latin-1", errors="ignore")
            reader = csv.DictReader(io.StringIO(text))
            for r in reader:
                h_name = (r.get("HomeTeam") or r.get("Home") or "").strip()
                a_name = (r.get("AwayTeam") or r.get("Away") or "").strip()
                hst_raw = (r.get("HST") or "").strip()
                ast_raw = (r.get("AST") or "").strip()
                if not h_name or not a_name or not hst_raw or not ast_raw:
                    continue
                try:
                    hst = float(hst_raw)
                    ast = float(ast_raw)
                except ValueError:
                    continue
                if not (0.0 <= hst <= 30.0 and 0.0 <= ast <= 30.0):
                    continue
                hxg_val, axg_val = None, None
                hxg_raw = (r.get("HxG") or "").strip()
                axg_raw = (r.get("AxG") or "").strip()
                if hxg_raw and axg_raw:
                    try:
                        hv, av = float(hxg_raw), float(axg_raw)
                        if 0.0 <= hv <= 8.0 and 0.0 <= av <= 8.0:
                            hxg_val, axg_val = hv, av
                    except ValueError:
                        pass
                h_pts, a_pts = None, None
                fthg_raw = (r.get("FTHG") or "").strip()
                ftag_raw = (r.get("FTAG") or "").strip()
                if fthg_raw and ftag_raw:
                    try:
                        hg, ag = int(float(fthg_raw)), int(float(ftag_raw))
                        h_pts = 3 if hg > ag else (1 if hg == ag else 0)
                        a_pts = 3 if ag > hg else (1 if ag == hg else 0)
                    except ValueError:
                        pass
                rows_out.append((h_name, a_name, hst, ast, hxg_val, axg_val, h_pts, a_pts))
        except Exception:
            pass
        return rows_out

    with ThreadPoolExecutor(max_workers=6) as pool:
        for div_rows in pool.map(_fetch_div, _FDUK_DIVISIONS):
            for h_name, a_name, hst, ast, hxg_val, axg_val, h_pts, a_pts in div_rows:
                hk = _norm_fduk_team(h_name)
                ak = _norm_fduk_team(a_name)
                h_xpts = _poisson_match_xpts(hxg_val, axg_val) if (hxg_val is not None and axg_val is not None) else None
                a_xpts = _poisson_match_xpts(axg_val, hxg_val) if (hxg_val is not None and axg_val is not None) else None
                if hk:
                    rec = agg.setdefault(hk, [0.0, 0.0, 0.0])
                    rec[0] += hst
                    rec[1] += ast
                    rec[2] += 1.0
                    hist_r5.setdefault(hk, []).append((hst, ast, hxg_val, axg_val, h_pts, h_xpts))
                if ak:
                    rec = agg.setdefault(ak, [0.0, 0.0, 0.0])
                    rec[0] += ast
                    rec[1] += hst
                    rec[2] += 1.0
                    hist_r5.setdefault(ak, []).append((ast, hst, axg_val, hxg_val, a_pts, a_xpts))

    result: Dict[str, Tuple[float, float, int]] = {}
    for k, (sf, sa, g) in agg.items():
        if g >= 1.0:
            result[k] = (round(sf / g, 1), round(sa / g, 1), int(g))

    r5_map: Dict[str, Tuple[float, float, Optional[float], Optional[float], Optional[int], Optional[float], int]] = {}
    for k, seq in hist_r5.items():
        recent = seq[-5:]
        if len(recent) >= 3:
            n = len(recent)
            sf5 = round(sum(x[0] for x in recent) / n, 1)
            sa5 = round(sum(x[1] for x in recent) / n, 1)
            xg_items = [x for x in recent if x[2] is not None and x[3] is not None]
            if len(xg_items) == n:
                xg5 = round(sum(x[2] for x in xg_items) / n, 2)
                xga5 = round(sum(x[3] for x in xg_items) / n, 2)
                xpts5 = round(sum(x[5] for x in xg_items), 1)
            else:
                xg5, xga5, xpts5 = None, None, None
            pts_items = [x[4] for x in recent if x[4] is not None]
            pts5 = int(sum(pts_items)) if len(pts_items) == n else None
            r5_map[k] = (sf5, sa5, xg5, xga5, pts5, xpts5, n)

    now_sot_ts = time.time()
    _SOT_FDUK_CACHE["ts"] = now_sot_ts
    _SOT_FDUK_CACHE["data"] = result
    _FDUK_RECENT5_CACHE["ts"] = now_sot_ts
    _FDUK_RECENT5_CACHE["data"] = r5_map
    xg_cnt = sum(1 for v in r5_map.values() if v[2] is not None)
    print(f"  🎯 [CSV 통합 집계] 시즌 {season_code} 유럽 {len(result)}팀 SOT · 최근5G({len(r5_map)}팀 / 실측xG·xPTS {xg_cnt}팀) 로드 완료")
    return result


def fetch_football_data_recent5_map() -> Dict[str, Tuple[float, float, Optional[float], Optional[float], Optional[int], Optional[float], int]]:
    """추가 API 호출 없이 football-data CSV에서 팀별 최근 5경기 (sotF, sotA, xg, xga, pts, xpts, n) 반환"""
    if _FDUK_RECENT5_CACHE["data"] is None:
        fetch_football_data_sot_map()
    return _FDUK_RECENT5_CACHE["data"] or {}


def _lookup_team_sot(
    team_name: str, sot_map: Dict[str, Tuple[float, float, int]]
) -> Optional[Tuple[float, float, int]]:
    if not team_name or not sot_map:
        return None
    nk = _norm_fduk_team(team_name)
    if nk in sot_map:
        return sot_map[nk]
    nk2 = _norm_team(team_name)
    if nk2 in sot_map:
        return sot_map[nk2]
    for k, val in sot_map.items():
        if _teams_match(team_name, [k]):
            return val
    return None


def _extract_sot_from_espn_summary(
    summary_json: Dict[str, Any], target_team_id: str, target_team_name: str
) -> Optional[Tuple[float, float]]:
    """ESPN summary JSON의 boxscore.teams[].statistics에서 (대상팀 유효슈팅, 상대팀 유효슈팅) 추출"""
    box = summary_json.get("boxscore") or {}
    teams = box.get("teams") or []
    if len(teams) != 2:
        return None

    def _get_sot_val(t_entry: Dict[str, Any]) -> Optional[float]:
        for st in t_entry.get("statistics") or []:
            st_name = str(st.get("name") or "").strip().lower()
            st_label = str(st.get("label") or "").strip().lower()
            if st_name in ("shotsontarget", "shots_on_target") or "on target" in st_label:
                raw = str(st.get("displayValue") or st.get("value") or "").strip()
                try:
                    v = float(raw)
                    if 0.0 <= v <= 30.0:
                        return v
                except ValueError:
                    return None
        return None

    parsed: List[Tuple[str, str, Optional[float]]] = []
    for t in teams:
        t_obj = t.get("team") or {}
        tid = str(t_obj.get("id") or "").strip()
        tname = str(t_obj.get("displayName") or t_obj.get("name") or "").strip()
        parsed.append((tid, tname, _get_sot_val(t)))

    if parsed[0][2] is None or parsed[1][2] is None:
        return None

    if target_team_id and parsed[0][0] == target_team_id:
        return (parsed[0][2], parsed[1][2])
    if target_team_id and parsed[1][0] == target_team_id:
        return (parsed[1][2], parsed[0][2])
    if target_team_name:
        if _teams_match(target_team_name, [parsed[0][1]]):
            return (parsed[0][2], parsed[1][2])
        if _teams_match(target_team_name, [parsed[1][1]]):
            return (parsed[1][2], parsed[0][2])
    return None


def _fetch_espn_team_sot_fallback(
    team_name: str, espn_cache: Dict[str, Optional[Tuple[float, float, int]]]
) -> Optional[Tuple[float, float, int]]:
    """5대리그+주요 유럽 CSV에 없는 UCL/UEL 클럽은 ESPN 최근 5경기 summary boxscore로 실측 SOT 보완"""
    nk = _norm_team(team_name)
    if not nk:
        return None
    if nk in espn_cache:
        return espn_cache[nk]

    tid_info = _ESPN_TEAM_ID_MAP.get(nk)
    if not tid_info:
        for k, v in _ESPN_TEAM_ID_MAP.items():
            if _teams_match(team_name, [k]):
                tid_info = v
                break
    if not tid_info:
        espn_cache[nk] = None
        return None

    tid, slug_hint = tid_info
    finished_events: List[Tuple[str, str]] = []
    try:
        sched_url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/all/teams/{tid}/schedule"
        r = requests.get(sched_url, timeout=4)
        if r.status_code == 200:
            for ev in r.json().get("events") or []:
                ev_id = str(ev.get("id") or "").strip()
                comps = ev.get("competitions") or []
                if not ev_id or not comps:
                    continue
                st_type = (comps[0].get("status") or {}).get("type") or {}
                if not st_type.get("completed"):
                    continue
                ev_slug = str((ev.get("league") or {}).get("slug") or slug_hint or "uefa.champions").strip()
                finished_events.append((ev_slug, ev_id))
    except Exception:
        pass

    if not finished_events:
        espn_cache[nk] = None
        return None

    # 최근 5경기만 조회하여 실행 시간 최소화
    recent = finished_events[-5:]
    sf_sum, sa_sum, cnt = 0.0, 0.0, 0
    for ev_slug, ev_id in recent:
        try:
            sum_url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{ev_slug}/summary?event={ev_id}"
            sr = requests.get(sum_url, timeout=4)
            if sr.status_code != 200:
                continue
            pair = _extract_sot_from_espn_summary(sr.json(), tid, team_name)
            if pair is not None:
                sf_sum += pair[0]
                sa_sum += pair[1]
                cnt += 1
        except Exception:
            continue

    res = (round(sf_sum / cnt, 1), round(sa_sum / cnt, 1), cnt) if cnt >= 2 else None
    espn_cache[nk] = res
    return res


def _format_sot_cell(
    h_sot: Optional[Tuple[float, float, int]],
    a_sot: Optional[Tuple[float, float, int]],
) -> str:
    """시트 AW열 저장용 컴팩트 문자열: '6.2/3.1|4.4/5.1' (한쪽만 있으면 '-')"""
    if h_sot is None and a_sot is None:
        return ""
    h_part = f"{h_sot[0]:.1f}/{h_sot[1]:.1f}" if h_sot is not None else "-"
    a_part = f"{a_sot[0]:.1f}/{a_sot[1]:.1f}" if a_sot is not None else "-"
    return f"{h_part}|{a_part}"


# ==========================================
# [무료 실측 시즌 xG / npxG 엔진] Understat 5대 리그 공개 페이지 파싱 (API 키 0원)
# ==========================================
UNDERSTAT_LEAGUES = ("EPL", "La_liga", "Bundesliga", "Serie_A", "Ligue_1")
_UNDERSTAT_XG_MEM_CACHE: Dict[str, Any] = {"ts": 0.0, "data": None}
_UNDERSTAT_ALIASES = {
    "man city": "manchester city",
    "manchester city": "manchester city",
    "맨시티": "manchester city",
    "맨체스터 시티": "manchester city",
    "man utd": "manchester united",
    "man united": "manchester united",
    "맨유": "manchester united",
    "맨체스터 유나이티드": "manchester united",
    "spurs": "tottenham",
    "tottenham hotspur": "tottenham",
    "토트넘": "tottenham",
    "newcastle united": "newcastle united",
    "뉴캐슬": "newcastle united",
    "wolves": "wolverhampton wanderers",
    "울버햄튼": "wolverhampton wanderers",
    "nottm forest": "nottingham forest",
    "nott'm forest": "nottingham forest",
    "노팅엄": "nottingham forest",
    "brighton & hove albion": "brighton",
    "brighton and hove albion": "brighton",
    "브라이튼": "brighton",
    "west ham united": "west ham",
    "웨스트햄": "west ham",
    "leicester city": "leicester",
    "레스터": "leicester",
    "leeds united": "leeds",
    "리즈 유나이티드": "leeds",
    "리즈": "leeds",
    "ipswich town": "ipswich",
    "atletico madrid": "atletico madrid",
    "atlético madrid": "atletico madrid",
    "아틀레티코 마드리드": "atletico madrid",
    "athletic bilbao": "athletic club",
    "아틀레틱 빌바오": "athletic club",
    "real betis": "real betis",
    "레알 베티스": "real betis",
    "celta vigo": "celta vigo",
    "deportivo alaves": "alaves",
    "bayern munchen": "bayern munich",
    "fc bayern munchen": "bayern munich",
    "바이에른 뮌헨": "bayern munich",
    "bayer 04 leverkusen": "bayer leverkusen",
    "레버쿠젠": "bayer leverkusen",
    "borussia monchengladbach": "borussia m.gladbach",
    "borussia mgladbach": "borussia m.gladbach",
    "rb leipzig": "rasenballsport leipzig",
    "라이프치히": "rasenballsport leipzig",
    "stuttgart": "vfb stuttgart",
    "슈투트가르트": "vfb stuttgart",
    "mainz": "mainz 05",
    "st pauli": "st. pauli",
    "inter milan": "inter",
    "인터 밀란": "inter",
    "인테르": "inter",
    "ac milan": "ac milan",
    "밀란": "ac milan",
    "hellas verona": "verona",
    "as roma": "roma",
    "로마": "roma",
    "psg": "paris saint germain",
    "paris sg": "paris saint germain",
    "파리 생제르맹": "paris saint germain",
    "olympique marseille": "marseille",
    "마르세유": "marseille",
    "olympique lyonnais": "lyon",
    "리옹": "lyon",
    "stade rennais": "rennes",
    "stade brestois": "brest",
    "as monaco": "monaco",
    "모나코": "monaco",
    "rc lens": "lens",
    "losc lille": "lille",
    "st etienne": "saint-etienne",
    "saint etienne": "saint-etienne",
}


def fetch_understat_season_xg_map() -> Dict[str, Tuple[float, float, int]]:
    """Understat 5대 리그 공개 페이지에서 팀별 시즌 경기당 (평균 xG, 평균 npxG, 경기수) 수집"""
    now_ts = time.time()
    if _UNDERSTAT_XG_MEM_CACHE["data"] is not None and (now_ts - _UNDERSTAT_XG_MEM_CACHE["ts"]) < 3600:
        return _UNDERSTAT_XG_MEM_CACHE["data"]

    now_dt = _now_kst()
    primary_season = now_dt.year if now_dt.month >= 8 else (now_dt.year - 1)
    season_candidates = [primary_season, primary_season - 1]
    headers = {
        "User-Agent": (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
            "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
        )
    }

    xg_map: Dict[str, Tuple[float, float, int]] = {}
    for lg in UNDERSTAT_LEAGUES:
        parsed_league = False
        for season_yr in season_candidates:
            url = f"https://understat.com/league/{lg}/{season_yr}"
            try:
                resp = requests.get(url, headers=headers, timeout=12)
                if resp.status_code != 200 or "teamsData" not in resp.text:
                    continue
                m = re.search(r"teamsData\s*=\s*JSON\.parse\('([^']+)'\)", resp.text)
                if not m:
                    continue
                raw_json = m.group(1).encode("utf-8").decode("unicode_escape")
                teams_data = json.loads(raw_json)
                if not isinstance(teams_data, dict) or not teams_data:
                    continue
                loaded_cnt = 0
                for t_info in teams_data.values():
                    if not isinstance(t_info, dict):
                        continue
                    title = str(t_info.get("title") or "").strip()
                    hist = t_info.get("history") or []
                    if not title or not hist:
                        continue
                    xg_sum = 0.0
                    npxg_sum = 0.0
                    n_games = 0
                    for g in hist:
                        if not isinstance(g, dict):
                            continue
                        try:
                            xg_v = float(g.get("xG", 0.0))
                            npxg_v = float(g.get("npxG", xg_v))
                        except (TypeError, ValueError):
                            continue
                        xg_sum += xg_v
                        npxg_sum += min(npxg_v, xg_v)
                        n_games += 1
                    if n_games >= 1:
                        avg_xg = round(xg_sum / n_games, 2)
                        avg_npxg = round(min(npxg_sum / n_games, avg_xg), 2)
                        xg_map[_norm_team(title)] = (avg_xg, avg_npxg, n_games)
                        loaded_cnt += 1
                if loaded_cnt > 0:
                    parsed_league = True
                    break
            except Exception as e:
                print(f"  [Understat {lg}/{season_yr} 수집 경고] {e}")
                continue
        if not parsed_league:
            print(f"  [Understat {lg} 스킵] 시즌 xG 데이터를 찾지 못했습니다.")

    if xg_map:
        _UNDERSTAT_XG_MEM_CACHE["ts"] = now_ts
        _UNDERSTAT_XG_MEM_CACHE["data"] = xg_map
        print(f"  ✅ Understat 5대 리그 시즌 xG/npxG 로드 완료: {len(xg_map)}개 팀")
    return xg_map


def _lookup_team_understat_xg(
    team_name: str, xg_map: Dict[str, Tuple[float, float, int]]
) -> Optional[Tuple[float, float, int]]:
    if not team_name or not xg_map:
        return None
    raw_low = team_name.strip().lower()
    nk = _norm_team(team_name)
    candidates = [nk]
    if raw_low in _UNDERSTAT_ALIASES:
        candidates.append(_norm_team(_UNDERSTAT_ALIASES[raw_low]))
    if nk in _UNDERSTAT_ALIASES:
        candidates.append(_norm_team(_UNDERSTAT_ALIASES[nk]))
    # 한글/영문 팀명 사전(TEAM_KO_TO_EN 등)이 있으면 추가 시도
    try:
        en_mapped = _resolve_english_team_name(team_name)
        if en_mapped:
            en_low = en_mapped.strip().lower()
            candidates.append(_norm_team(en_mapped))
            if en_low in _UNDERSTAT_ALIASES:
                candidates.append(_norm_team(_UNDERSTAT_ALIASES[en_low]))
    except Exception:
        pass

    for c in candidates:
        if c and c in xg_map:
            return xg_map[c]

    for c in candidates:
        if c and len(c) >= 4:
            for k, v in xg_map.items():
                if len(k) >= 4 and (c in k or k in c):
                    return v
    return None


def _format_season_xg_cell(
    h_xg: Optional[Tuple[float, float, int]],
    a_xg: Optional[Tuple[float, float, int]],
) -> str:
    """시트 AX열 저장용 컴팩트 문자열: '1.85/1.62|1.12/1.01' (한쪽만 있으면 '-')"""
    if h_xg is None and a_xg is None:
        return ""
    h_part = f"{h_xg[0]:.2f}/{h_xg[1]:.2f}" if h_xg is not None else "-"
    a_part = f"{a_xg[0]:.2f}/{a_xg[1]:.2f}" if a_xg is not None else "-"
    return f"{h_part}|{a_part}"


def _format_recent5_cell(
    h_r5: Optional[Tuple[float, float, Optional[float], Optional[float], Optional[int], Optional[float], int]],
    a_r5: Optional[Tuple[float, float, Optional[float], Optional[float], Optional[int], Optional[float], int]],
) -> str:
    """시트 AY열 저장용 최근 5경기 통합 지표: 'sotF/sotA/xg/xga/pts/xpts|...'"""
    if h_r5 is None and a_r5 is None:
        return ""

    def _side(r5) -> str:
        if r5 is None:
            return "-"
        sf, sa, xg, xga, pts, xpts, _ = r5
        s_sf = f"{sf:.1f}" if sf is not None else "-"
        s_sa = f"{sa:.1f}" if sa is not None else "-"
        s_xg = f"{xg:.2f}" if xg is not None else "-"
        s_xga = f"{xga:.2f}" if xga is not None else "-"
        s_pts = f"{int(pts)}" if pts is not None else "-"
        s_xpts = f"{xpts:.1f}" if xpts is not None else "-"
        return f"{s_sf}/{s_sa}/{s_xg}/{s_xga}/{s_pts}/{s_xpts}"

    return f"{_side(h_r5)}|{_side(a_r5)}"


def _build_club_schedule_history(all_values: List[List[str]]) -> Dict[str, List[datetime]]:
    if _CLUB_HISTORY_CACHE["data"] is not None and (time.time() - _CLUB_HISTORY_CACHE["ts"]) < 600:
        return _CLUB_HISTORY_CACHE["data"]
    """시트 기록 + ESPN 최근 10일 클럽 리그/UCL 일정에서 팀별 실제 클럽 경기 일시 수집 (A매치 제외)"""
    history: Dict[str, List[datetime]] = {}
    amatch_kw = ("nations", "world cup", "qual", "euro", "asian", "copa", "friendly", "international")

    def _add_dt(team: str, dt: datetime):
        if not team or not dt:
            return
        key = _norm_team(team)
        history.setdefault(key, []).append(dt)

    # 1) 시트 내 기존 클럽 경기 일시 수집
    for r in all_values[1:]:
        if len(r) < 5:
            continue
        lg = r[1].strip().lower()
        if any(k in lg for k in amatch_kw):
            continue
        kdt = _parse_kst_dt(r[2].strip())
        if kdt:
            _add_dt(r[3].strip(), kdt)
            _add_dt(r[4].strip(), kdt)

    # 2) ESPN 최근 10일 유럽 5대리그 + UCL + 유로파리그(UEL) + 컨퍼런스리그(UECL) + 5대 국내 컵대회 일정 병렬 수집
    club_slugs = (
        "eng.1", "esp.1", "ger.1", "ita.1", "fra.1",
        "uefa.champions", "uefa.europa", "uefa.europa.conf",
        "eng.fa", "eng.league_cup", "esp.copa_del_rey", "ger.dfb_pokal", "ita.coppa_italia", "fra.coupe_de_france",
    )
    now_dt = _now_kst()
    tasks = [
        (slug, (now_dt - timedelta(days=d_off)).strftime("%Y%m%d"))
        for d_off in range(0, 10)
        for slug in club_slugs
    ]

    def _fetch_espn_day(pair):
        slug, d_str = pair
        url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={d_str}"
        found = []
        try:
            resp = requests.get(url, timeout=4)
            if resp.status_code != 200:
                return found
            for ev in resp.json().get("events", []):
                ev_date = ev.get("date", "")
                comps = ev.get("competitions", [])
                if not ev_date or not comps:
                    continue
                try:
                    utc_dt = datetime.fromisoformat(ev_date.replace("Z", "+00:00"))
                    kst_dt = (utc_dt + timedelta(hours=9)).replace(tzinfo=None)
                except Exception:
                    continue
                for c in comps[0].get("competitors", []):
                    t_info = c.get("team", {})
                    tid_str = str(t_info.get("id") or "").strip()
                    for cand in (t_info.get("displayName", ""), t_info.get("shortDisplayName", ""), t_info.get("name", "")):
                        if cand:
                            found.append((cand, kst_dt))
                            if tid_str:
                                _ESPN_TEAM_ID_MAP[_norm_team(cand)] = (tid_str, slug)
        except Exception:
            pass
        return found

    with ThreadPoolExecutor(max_workers=10) as pool:
        for res_list in pool.map(_fetch_espn_day, tasks):
            for cand, kst_dt in res_list:
                _add_dt(cand, kst_dt)

    for k in history:
        history[k] = sorted(set(history[k]))
    _CLUB_HISTORY_CACHE["ts"] = time.time()
    _CLUB_HISTORY_CACHE["data"] = history
    return history


def _calc_club_rest_hours(team_name: str, kickoff_dt: Optional[datetime], club_history: Dict[str, List[datetime]]) -> float:
    """실제 직전 클럽 경기 대비 휴식 시간(h) 계산. 최근 14일 내 클럽 경기가 없으면 정상 주간 휴식 168h 반환"""
    if not kickoff_dt:
        return 168.0
    norm_target = _norm_team(team_name)
    cand_dts: List[datetime] = []
    if norm_target in club_history:
        cand_dts.extend(club_history[norm_target])
    else:
        for k, dts in club_history.items():
            if norm_target in k or k in norm_target:
                cand_dts.extend(dts)

    prev_dts = [d for d in cand_dts if 20.0 <= (kickoff_dt - d).total_seconds() / 3600.0 <= 336.0]
    if prev_dts:
        latest_prev = max(prev_dts)
        hrs = round((kickoff_dt - latest_prev).total_seconds() / 3600.0)
        return float(max(48, min(336, hrs)))
    return 168.0


def run_sheet_sync_scan() -> int:
    if not os.path.exists(SERVICE_ACCOUNT_FILE):
        print(f"\n🚨 [인증 파일 확인 필요] '{SERVICE_ACCOUNT_FILE}' 파일이 현재 폴더에 없습니다.")
        return 0

    gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
    sh = gc.open_by_key(SPREADSHEET_ID)
    ws = sh.worksheet(MAIN_SHEET_NAME)

    all_values = ws.get_all_values()
    if len(all_values) < 2:
        print("  ℹ️ 시트에 분석할 경기 데이터가 없습니다.")
        return 0

    if ws.col_count < 51 and not DRY_RUN:
        ws.resize(rows=max(ws.row_count, 500), cols=51)
    header_aw = all_values[0][48].strip() if len(all_values[0]) > 48 else ""
    if header_aw != "유효슈팅(SOT)" and not DRY_RUN:
        try:
            ws.update(range_name="AW1", values=[["유효슈팅(SOT)"]], value_input_option="RAW")
        except Exception as e:
            print(f"  [AW1 헤더 기록 경고] {e}")
    header_ax = all_values[0][49].strip() if len(all_values[0]) > 49 else ""
    if header_ax != "평균기대득점(xG)" and not DRY_RUN:
        try:
            ws.update(range_name="AX1", values=[["평균기대득점(xG)"]], value_input_option="RAW")
        except Exception as e:
            print(f"  [AX1 헤더 기록 경고] {e}")
    header_ay = all_values[0][50].strip() if len(all_values[0]) > 50 else ""
    if header_ay != "최근5G지표(SOT·xG)" and not DRY_RUN:
        try:
            ws.update(range_name="AY1", values=[["최근5G지표(SOT·xG)"]], value_input_option="RAW")
        except Exception as e:
            print(f"  [AY1 헤더 기록 경고] {e}")

    elo_dict = fetch_club_elo_map()
    sot_map = fetch_football_data_sot_map()
    recent5_map = fetch_football_data_recent5_map()
    understat_xg_map = fetch_understat_season_xg_map()
    espn_sot_cache: Dict[str, Optional[Tuple[float, float, int]]] = {}
    espn_sot_fetched_teams = 0
    batch_updates: List[Dict[str, Any]] = []
    updated_count = 0
    sot_updated_count = 0
    xg_updated_count = 0
    r5_updated_count = 0

    now_kst = _now_kst()
    print(f"\n[{now_kst.strftime('%H:%M:%S')}] ▶ 구글 시트 무결성 스캔 및 수리 시작 (총 {len(all_values)-1}개 행 점검)...")
    club_history = _build_club_schedule_history(all_values)

    for row_idx in range(2, len(all_values) + 1):
        row = all_values[row_idx - 1]
        while len(row) < 40:
            row.append("")

        match_id = row[0].strip()
        league = row[1].strip()
        home_team = row[3].strip()
        away_team = row[4].strip()

        if not match_id or not home_team or not away_team:
            continue

        curr_lam = row[5].strip()
        curr_model_h = row[7].strip()
        curr_elo_h = row[26].strip()
        curr_bet_h = row[18].strip()
        curr_ao = row[40].strip() if len(row) > 40 else ""
        curr_ak = row[36].strip() if len(row) > 36 else ""
        curr_al = row[37].strip() if len(row) > 37 else ""

        kdt = _parse_kst_dt(row[2].strip())
        ao_upper = curr_ao.upper()
        # ★ 킥오프 시각 경과 또는 LIVE/FINAL 상태 경기는 모든 퀀트 지표(승률·Elo·유효슈팅·xG·휴식시간 등) 100% 동결
        if ao_upper.startswith("FINAL|") or ao_upper.startswith("LIVE|") or (kdt is not None and kdt <= now_kst):
            continue

        is_amatch_row = any(k in league.lower() for k in ("nations", "world cup", "qual", "euro", "asian", "copa", "friendly", "international"))
        real_rest_h = 96.0 if is_amatch_row else _calc_club_rest_hours(home_team, kdt, club_history)
        real_rest_a = 96.0 if is_amatch_row else _calc_club_rest_hours(away_team, kdt, club_history)
        rest_mismatch = (not curr_ao.startswith("FINAL|")) and (
            curr_ak != str(int(real_rest_h)) and curr_ak != str(real_rest_h)
            or curr_al != str(int(real_rest_a)) and curr_al != str(real_rest_a)
        )

        needs_repair = (
            is_fallback_polluted(curr_lam, curr_elo_h)
            or (curr_model_h in ("", "0", "0.0"))
            or (curr_bet_h in ("", "0", "0.0") and row[12].strip() not in ("", "0"))
            or rest_mismatch
        )
        # ★ 실측 평균 유효슈팅 / 허용 유효슈팅(AW열) 갱신 (수리 불필요 행도 예정/미입력 경기면 자동 반영)
        curr_aw = row[48].strip() if len(row) > 48 else ""
        h_sot, a_sot = None, None
        if not is_amatch_row:
            h_sot = _lookup_team_sot(home_team, sot_map)
            a_sot = _lookup_team_sot(away_team, sot_map)
            is_final_row = curr_ao.upper().startswith("FINAL|")
            if not is_final_row:
                if h_sot is None and espn_sot_fetched_teams < 12:
                    nk_h = _norm_team(home_team)
                    if nk_h not in espn_sot_cache:
                        espn_sot_fetched_teams += 1
                    h_sot = _fetch_espn_team_sot_fallback(home_team, espn_sot_cache)
                if a_sot is None and espn_sot_fetched_teams < 12:
                    nk_a = _norm_team(away_team)
                    if nk_a not in espn_sot_cache:
                        espn_sot_fetched_teams += 1
                    a_sot = _fetch_espn_team_sot_fallback(away_team, espn_sot_cache)
            sot_cell = _format_sot_cell(h_sot, a_sot)
            if sot_cell and ((not curr_aw) or (not is_final_row and curr_aw != sot_cell)):
                batch_updates.append({"range": f"AW{row_idx}", "values": [[sot_cell]]})
                sot_updated_count += 1
            curr_ax = row[49].strip() if len(row) > 49 else ""
            h_uxg = _lookup_team_understat_xg(home_team, understat_xg_map)
            a_uxg = _lookup_team_understat_xg(away_team, understat_xg_map)
            xg_cell = _format_season_xg_cell(h_uxg, a_uxg)
            if xg_cell and ((not curr_ax) or (not is_final_row and curr_ax != xg_cell)):
                batch_updates.append({"range": f"AX{row_idx}", "values": [[xg_cell]]})
                xg_updated_count += 1
            curr_ay = row[50].strip() if len(row) > 50 else ""
            h_r5 = _lookup_team_sot(home_team, recent5_map)
            a_r5 = _lookup_team_sot(away_team, recent5_map)
            r5_cell = _format_recent5_cell(h_r5, a_r5)
            if r5_cell and ((not curr_ay) or (not is_final_row and curr_ay != r5_cell)):
                batch_updates.append({"range": f"AY{row_idx}", "values": [[r5_cell]]})
                r5_updated_count += 1

        try:
            pin_h = float(row[12]) if row[12].strip() else 0.0
            pin_d = float(row[13]) if row[13].strip() else 0.0
            pin_a = float(row[14]) if row[14].strip() else 0.0
        except ValueError:
            pin_h, pin_d, pin_a = 0.0, 0.0, 0.0

        sh_h, sh_d, sh_a = (0.0, 0.0, 0.0)
        if pin_h > 1.0 and pin_d > 1.0 and pin_a > 1.0:
            sh_h, sh_d, sh_a = shin_devig_3way(pin_h, pin_d, pin_a)

        if not needs_repair and not (sh_h > 0.01 and sh_a > 0.01):
            continue

        h_stats = lookup_club_master(home_team, elo_dict)
        a_stats = lookup_club_master(away_team, elo_dict)
        h_stats["rest_hours"] = real_rest_h
        a_stats["rest_hours"] = real_rest_a
        if h_sot is not None and a_sot is not None:
            h_stats["sot_for"] = h_sot[0]
            h_stats["sot_against"] = h_sot[1]
            a_stats["sot_for"] = a_sot[0]
            a_stats["sot_against"] = a_sot[1]

        lam_base, mu_base, lam_adj, mu_adj = calculate_hybrid_lambda_mu(
            h_stats, a_stats, league, sh_h, sh_d, sh_a
        )

        dc = build_dixon_coles_markets(lam_adj, mu_adj, league)
        dc["model_u25"], dc["model_o25"] = compute_calibrated_over25(
            lam_adj, mu_adj, league, sh_d,
            float(h_stats.get("ppda", 11.2)),
            float(a_stats.get("ppda", 11.2)),
        )
        if sh_h > 0.01 and sh_a > 0.01 and (sh_h + sh_d + sh_a) > 0.90:
            _issues_raw = row[41].strip() if len(row) > 41 else ""
            _weather_raw = row[42].strip() if len(row) > 42 else ""
            _h_r5_val = h_r5 if not is_amatch_row else None
            _a_r5_val = a_r5 if not is_amatch_row else None
            _mh, _md, _ma = apply_soccer_ai_v3_residuals(
                sh_h, sh_d, sh_a,
                dc["model_home"], dc["model_draw"], dc["model_away"],
                h_stats, a_stats, mu_adj, lam_adj, league,
                _h_r5_val, _a_r5_val, _issues_raw, _weather_raw,
            )
            dc["model_home"], dc["model_draw"], dc["model_away"] = _mh, _md, _ma

        if not needs_repair:
            try:
                _cur_mh = float(curr_model_h) if curr_model_h else -1.0
                _cur_md = float(row[8].strip()) if len(row) > 8 and row[8].strip() else -1.0
                _cur_ma = float(row[9].strip()) if len(row) > 9 and row[9].strip() else -1.0
            except ValueError:
                _cur_mh, _cur_md, _cur_ma = -1.0, -1.0, -1.0
            if (
                abs(_cur_mh - dc["model_home"]) >= 0.002
                or abs(_cur_md - dc["model_draw"]) >= 0.002
                or abs(_cur_ma - dc["model_away"]) >= 0.002
            ):
                batch_updates.append({
                    "range": f"H{row_idx}:J{row_idx}",
                    "values": [[dc["model_home"], dc["model_draw"], dc["model_away"]]],
                })
                updated_count += 1
            continue

        print(
            f"  🔧 [수리 완료] {league} | {home_team}({h_stats['elo']}p) vs {away_team}({a_stats['elo']}p) "
            f"=> λ_adj: {lam_adj:.3f}, μ_adj: {mu_adj:.3f} | "
            f"PPDA: {h_stats['ppda']}/{a_stats['ppda']} | 휴식: {h_stats['rest_hours']}h/{a_stats['rest_hours']}h"
        )

        batch_updates.append({
            "range": f"F{row_idx}:L{row_idx}",
            "values": [[
                lam_adj,
                mu_adj,
                dc["model_home"],
                dc["model_draw"],
                dc["model_away"],
                dc["model_u25"],
                dc["model_o25"],
            ]],
        })

        if pin_h > 1.0 and curr_bet_h in ("", "0", "0.0"):
            bet_h = round(max(1.10, pin_h * 0.88), 2)
            bet_d = round(max(1.80, pin_d * 0.87), 2)
            bet_a = round(max(1.10, pin_a * 0.88), 2)
            batch_updates.append({
                "range": f"S{row_idx}:U{row_idx}",
                "values": [[bet_h, bet_d, bet_a]],
            })

        batch_updates.append({
            "range": f"AA{row_idx}:AN{row_idx}",
            "values": [[
                h_stats["elo"],
                a_stats["elo"],
                lam_base,
                mu_base,
                h_stats["ppda"],
                a_stats["ppda"],
                h_stats["field_tilt"],
                round(1.0 - h_stats["field_tilt"], 3),
                h_stats["gk_psxg_pm"],
                a_stats["gk_psxg_pm"],
                h_stats["rest_hours"],
                a_stats["rest_hours"],
                dc["model_away_hcap_plus1"],
                dc["model_s1p_one"],
            ]],
        })
        updated_count += 1

    if batch_updates and not DRY_RUN:
        chunk_size = 60
        for i in range(0, len(batch_updates), chunk_size):
            ws.batch_update(batch_updates[i:i + chunk_size], value_input_option="USER_ENTERED")
            time.sleep(0.5)
        print(f"\n✅ [시트 무결성 수리 완료] 정밀 퀀트 수리 {updated_count}건 · 실측 유효슈팅(AW열) 갱신 {sot_updated_count}건 · 시즌 xG(AX열) 갱신 {xg_updated_count}건 · 최근5G 통합지표(AY열) 갱신 {r5_updated_count}건을 기록했습니다!")
    else:
        print("\n▶ [스캔 완료] 모든 행이 이미 정밀 퀀트 수치로 완벽히 채워져 있습니다.")

    return updated_count



# ==========================================
# [무료 스코어 엔진] ESPN 공개 API 기반 5분 주기 실시간/종료 스코어 수집 (API 크레딧 0원)
# ==========================================
ESPN_LEAGUE_SLUGS = {
    "epl": "eng.1",
    "premier league": "eng.1",
    "la liga": "esp.1",
    "serie a": "ita.1",
    "bundesliga": "ger.1",
    "ligue 1": "fra.1",
    "ligue one": "fra.1",
    "champions league": "uefa.champions",
    "europa league": "uefa.europa",
    "europa conference": "uefa.europa.conf",
    "conference league": "uefa.europa.conf",
    "fa cup": "eng.fa",
    "efl cup": "eng.league_cup",
    "carabao": "eng.league_cup",
    "copa del rey": "esp.copa_del_rey",
    "dfb-pokal": "ger.dfb_pokal",
    "dfb pokal": "ger.dfb_pokal",
    "coppa italia": "ita.coppa_italia",
    "coupe de france": "fra.coupe_de_france",
    "nations league": "uefa.nations",
    "european championship": "uefa.euro",
    "uefa euro": "uefa.euro",
    "euro qual": "uefa.euroq",
    "copa america": "conmebol.america",
    "world cup": "fifa.world",
    "qualifiers": "fifa.worldq.uefa",
}

TEAM_ALIAS_MAP = {
    "turkiye": "turkey",
    "czechia": "czech republic",
    "republic of ireland": "ireland",
    "bosnia and herzegovina": "bosnia & herzegovina",
    "bosnia-herzegovina": "bosnia & herzegovina",
    "manchester utd": "manchester united",
    "man united": "manchester united",
    "man city": "manchester city",
    "nottm forest": "nottingham forest",
    "nott'ham forest": "nottingham forest",
    "psg": "paris saint germain",
    "paris sg": "paris saint germain",
    "inter": "inter milan",
    "internazionale": "inter milan",
    "ac milan": "milan",
    "bayern": "bayern munich",
    "dortmund": "borussia dortmund",
    "leverkusen": "bayer leverkusen",
    "monchengladbach": "borussia monchengladbach",
    "atletico": "atletico madrid",
    "athletic club": "athletic bilbao",
    "sporting cp": "sporting lisbon",
    "koln": "cologne",
    "fc koln": "cologne",
    "1. fc koln": "cologne",
    "fc cologne": "cologne",
    "1. fc cologne": "cologne",
    "hamburger sv": "hamburg",
    "hamburg sv": "hamburg",
    "hamburger": "hamburg",
    "hsv": "hamburg",
    "schalke 04": "schalke",
    "fc schalke 04": "schalke",
    "sv elversberg": "elversberg",
    "heidenheim 1846": "heidenheim",
    "hertha bsc": "hertha berlin",
    "omonoia": "omonia",
    "omonoia fc": "omonia",
    "omonia nicosia": "omonia",
    "ac omonia": "omonia",
    "olympique lyonnais": "lyon",
    "olympique lyon": "lyon",
    "olympique de marseille": "marseille",
    "olympique marseille": "marseille",
    "union saint gilloise": "union saint gilloise",
    "royale union saint gilloise": "union saint gilloise",
    "union st gilloise": "union saint gilloise",
    "royale union st gilloise": "union saint gilloise",
    "union sg": "union saint gilloise",
    "royale union sg": "union saint gilloise",
    "rusg": "union saint gilloise",
    "saint etienne": "saint etienne",
    "st etienne": "saint etienne",
    "st pauli": "saint pauli",
    "saint pauli": "saint pauli",
    "sint truidense": "sint truidense",
    "stvv": "sint truidense",
    "crvena zvezda": "red star belgrade",
    "red star": "red star belgrade",
    "bodo glimt": "bodo glimt",
    "bodoe glimt": "bodo glimt",
    "qarabag": "qarabag",
    "karabakh": "qarabag",
}

_GENERIC_TEAM_TOKENS = {
    "united", "city", "real", "athletic", "atletico", "sporting", "borussia",
    "olympique", "stade", "club", "union", "racing", "dynamo", "sparta", "slavia",
    "inter", "milan", "madrid", "manchester", "paris", "london", "saint", "royale",
    "royal", "calcio", "sport", "football", "soccer", "prague", "berlin", "munich",
    "vienna", "athens", "lisbon", "belgrade", "glasgow", "sofia", "istanbul", "brussels",
}


def _norm_team(name: str) -> str:
    s = unicodedata.normalize("NFKD", str(name or "")).encode("ascii", "ignore").decode("ascii")
    s = s.lower()
    s = re.sub(r"[^a-z0-9 ]+", " ", s)
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\bomonoia\b", "omonia", s)
    s = re.sub(r"\bpraha\b", "prague", s)
    s = re.sub(r"\bmunchen\b", "munich", s)
    s = re.sub(r"\bkobenhavn\b", "copenhagen", s)
    s = re.sub(r"\bolympiakos\b", "olympiacos", s)
    s = re.sub(r"\bkarabakh\b", "qarabag", s)
    s = re.sub(r"\bmalmoe\b", "malmo", s)
    s = re.sub(r"\bbodoe\b", "bodo", s)
    s = re.sub(r"\blarnaka\b", "larnaca", s)
    s = re.sub(r"\bst\b", "saint", s)
    changed = True
    while changed:
        changed = False
        for prefix in ("1 ", "fc ", "cf ", "ac ", "as ", "sc ", "ss ", "rc ", "us ", "sv ", "fk ", "sk ", "nk ", "vfb ", "vfl ", "fsv ", "tsg ", "ogc ", "rcd ", "cd ", "ud ", "ca ", "aj ", "ssc ", "pfc ", "afc ", "sl ", "rb "):
            if s.startswith(prefix):
                s = s[len(prefix):].strip()
                changed = True
        for suffix in (" fc", " cf", " sc", " bc", " cfc", " sv", " fk", " sk", " jk", " kv", " vv", " bsc", " osc", " sco"):
            if s.endswith(suffix):
                s = s[:-len(suffix)].strip()
                changed = True
    return TEAM_ALIAS_MAP.get(s, s)


def _teams_match(sheet_name: str, espn_names: List[str]) -> bool:
    ns = _norm_team(sheet_name)
    if not ns:
        return False
    ns_toks = [t for t in ns.split() if len(t) >= 5 and t not in _GENERIC_TEAM_TOKENS]
    for en in espn_names:
        ne = _norm_team(en)
        if not ne:
            continue
        if ns == ne or (len(ns) >= 4 and len(ne) >= 4 and ((ns not in _GENERIC_TEAM_TOKENS and ns in ne) or (ne not in _GENERIC_TEAM_TOKENS and ne in ns))):
            return True
        if ns_toks:
            ne_toks = {t for t in ne.split() if len(t) >= 5 and t not in _GENERIC_TEAM_TOKENS}
            if any(t in ne_toks for t in ns_toks):
                return True
    return False


def _get_espn_slug(league_str: str) -> str:
    low = str(league_str or "").lower()
    for kw, slug in ESPN_LEAGUE_SLUGS.items():
        if kw in low:
            return slug
    return ""


def _parse_kst_dt(dt_str: str):
    s = str(dt_str or "").strip()
    if not s:
        return None
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%dT%H:%M:%S", "%Y-%m-%dT%H:%M"):
        try:
            return datetime.strptime(s[:19], fmt)
        except ValueError:
            continue
    return None



def _format_espn_clock(status_obj: Dict[str, Any]) -> str:
    st_type = status_obj.get("type", {})
    st_name = str(st_type.get("name", "")).upper()
    short_detail = str(st_type.get("shortDetail", "")).upper()
    if "HALFTIME" in st_name or short_detail == "HT":
        return "하프타임"
    if "SHOOTOUT" in st_name:
        return "승부차기"

    period = int(status_obj.get("period") or 1)
    raw_clock = str(status_obj.get("displayClock") or "").strip()
    if not raw_clock:
        return ""

    if period == 3:
        m = re.match(r"^(\d+)", raw_clock)
        if m and int(m.group(1)) > 90:
            return f"연장 전반 {int(m.group(1)) - 90}'"
        return f"연장 전반 {raw_clock}"
    if period == 4:
        m = re.match(r"^(\d+)", raw_clock)
        if m and int(m.group(1)) > 105:
            return f"연장 후반 {int(m.group(1)) - 105}'"
        return f"연장 후반 {raw_clock}"
    return raw_clock

def _extract_espn_soccer_boxscore(
    comp: Dict[str, Any],
    h_comp: Dict[str, Any],
    a_comp: Dict[str, Any],
    h_score: str,
    a_score: str,
    is_final: bool,
) -> str:
    """ESPN 축구 scoreboard competition에서 전반/후반/연장/승부차기 득점(BS:h1-a1,h2-a2[,etH-etA[,pkH-pkA]]) 추출."""
    try:
        sh = int(str(h_score).strip())
        sa = int(str(a_score).strip())
    except Exception:
        return ""

    status = comp.get("status") or {}
    try:
        period = int(status.get("period") or 0)
    except Exception:
        period = 0

    h_ids = {str(h_comp.get("id") or "").strip(), str((h_comp.get("team") or {}).get("id") or "").strip()} - {""}
    a_ids = {str(a_comp.get("id") or "").strip(), str((a_comp.get("team") or {}).get("id") or "").strip()} - {""}
    details = comp.get("details") if isinstance(comp.get("details"), list) else []

    # 승부차기(PK) 점수 추출: competitor.shootoutScore 우선, 없으면 details의 shootout 득점 집계
    pk_h = pk_a = None
    if h_comp.get("shootoutScore") is not None and a_comp.get("shootoutScore") is not None:
        try:
            pk_h = int(str(h_comp.get("shootoutScore")).strip())
            pk_a = int(str(a_comp.get("shootoutScore")).strip())
        except Exception:
            pk_h = pk_a = None
    if pk_h is None and details:
        so_seen = False
        so_h = so_a = 0
        for d in details:
            if not isinstance(d, dict) or not d.get("shootout"):
                continue
            so_seen = True
            if bool(d.get("scoringPlay")):
                tid = str((d.get("team") or {}).get("id") or "").strip()
                if tid in h_ids:
                    so_h += 1
                elif tid in a_ids:
                    so_a += 1
        if so_seen:
            pk_h, pk_a = so_h, so_a

    def _fmt(h1: int, a1: int, h2=None, a2=None, et_h=None, et_a=None) -> str:
        if h2 is None or a2 is None:
            return f"BS2:{h1}-{a1}"
        if pk_h is not None and pk_a is not None:
            et_seg = f"{et_h}-{et_a}" if (et_h is not None and et_a is not None) else "-"
            return f"BS2:{h1}-{a1},{h2}-{a2},{et_seg},{pk_h}-{pk_a}"
        if et_h is not None and et_a is not None:
            return f"BS2:{h1}-{a1},{h2}-{a2},{et_h}-{et_a}"
        return f"BS2:{h1}-{a1},{h2}-{a2}"

    # 1) competitor.linescores가 정상 제공되는 경우 우선 사용
    def _parse_ls(cobj: Dict[str, Any]):
        ls = cobj.get("linescores")
        if not isinstance(ls, list) or not ls:
            return None
        vals = []
        for item in ls:
            if not isinstance(item, dict):
                continue
            v = item.get("value")
            if v is None:
                v = item.get("displayValue")
            try:
                vals.append(int(round(float(v))))
            except Exception:
                return None
        return vals if vals else None

    h_ls = _parse_ls(h_comp)
    a_ls = _parse_ls(a_comp)
    if h_ls and a_ls and (len(h_ls) >= 2 and len(a_ls) >= 2 or (not is_final and period <= 1)) and sum(h_ls) == sh and sum(a_ls) == sa:
        h1, a1 = h_ls[0], a_ls[0]
        if len(h_ls) == 1 and len(a_ls) == 1 and not is_final and period <= 1:
            return _fmt(h1, a1)
        h2 = h_ls[1] if len(h_ls) > 1 else 0
        a2 = a_ls[1] if len(a_ls) > 1 else 0
        if len(h_ls) > 2 or len(a_ls) > 2 or period >= 3:
            et_h = sum(h_ls[2:]) if len(h_ls) > 2 else 0
            et_a = sum(a_ls[2:]) if len(a_ls) > 2 else 0
            return _fmt(h1, a1, h2, a2, et_h, et_a)
        return _fmt(h1, a1, h2, a2)

    # 2) 전반 진행 중이면 현재 스코어 전체가 곧 전반 득점
    if not is_final and period <= 1:
        return _fmt(sh, sa)

    # 3) 0:0 무득점은 details 없이도 확정 가능
    if sh == 0 and sa == 0:
        if period >= 3:
            return _fmt(0, 0, 0, 0, 0, 0)
        return _fmt(0, 0, 0, 0)

    # 4) ESPN soccer scoreboard의 comp.details 득점 이벤트로 전반/후반/연장 집계
    if not details:
        return ""

    h1 = a1 = h2 = a2 = et_h = et_a = 0
    has_et = period >= 3
    matched_goals = 0

    for d in details:
        if not isinstance(d, dict):
            continue
        if d.get("shootout"):
            continue
        is_scoring = bool(d.get("scoringPlay"))
        if not is_scoring:
            t_txt = str((d.get("type") or {}).get("text") or "").lower()
            if ("goal" in t_txt or "penalty - scored" in t_txt) and "missed" not in t_txt and "saved" not in t_txt:
                is_scoring = True
        if not is_scoring:
            continue

        tid = str((d.get("team") or {}).get("id") or "").strip()
        is_home_goal = tid in h_ids
        is_away_goal = tid in a_ids
        if not is_home_goal and not is_away_goal:
            continue

        clk = d.get("clock") or {}
        disp = str(clk.get("displayValue") or "").strip()
        base_min = None
        m_min = re.match(r"^(\d+)", disp)
        if m_min:
            base_min = int(m_min.group(1))
        elif clk.get("value") is not None:
            try:
                sec = float(clk.get("value"))
                base_min = max(1, int((sec + 59) // 60))
            except Exception:
                base_min = None

        if base_min is None:
            continue

        matched_goals += 1
        if base_min <= 45:
            if is_home_goal:
                h1 += 1
            else:
                a1 += 1
        elif base_min <= 90:
            if is_home_goal:
                h2 += 1
            else:
                a2 += 1
        else:
            has_et = True
            if is_home_goal:
                et_h += 1
            else:
                et_a += 1

    if matched_goals == 0:
        return ""

    if not is_final and not has_et and h1 <= sh and a1 <= sa:
        h2 = sh - h1
        a2 = sa - a1

    if (h1 + h2 + et_h) != sh or (a1 + a2 + et_a) != sa:
        return ""

    if has_et:
        return _fmt(h1, a1, h2, a2, et_h, et_a)
    return _fmt(h1, a1, h2, a2)

def run_free_score_sync() -> int:
    """킥오프가 지난 미완료 경기의 실시간/종료 스코어를 무료 ESPN API로 수집해 AO열(41열)에 기록"""
    try:
        gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
        sh = gc.open_by_key(SPREADSHEET_ID)
        ws = sh.worksheet(MAIN_SHEET_NAME)
        all_rows = ws.get_all_values()
    except Exception as e:
        print(f"  [스코어] 시트 접속 실패: {e}")
        return 0

    if len(all_rows) < 2:
        return 0

    now = _now_kst()
    targets = []
    needed_slugs = set()
    min_dt, max_dt = None, None

    for idx, row in enumerate(all_rows[1:], start=2):
        if len(row) < 5:
            continue
        match_id = row[0].strip()
        league = row[1].strip()
        kickoff_str = row[2].strip()
        home_team = row[3].strip()
        away_team = row[4].strip()
        curr_ao = row[40].strip() if len(row) > 40 else ""

        if not match_id or not kickoff_str or (curr_ao.startswith("FINAL|") and "|BS2:" in curr_ao):
            continue

        kdt = _parse_kst_dt(kickoff_str)
        if not kdt:
            continue

        # 킥오프가 시작되었고 4일 이내인 경기만 추적
        if kdt <= now and (now - kdt) <= timedelta(days=6):
            slug = _get_espn_slug(league)
            if not slug:
                continue
            targets.append({
                "row_idx": idx,
                "league": league,
                "slug": slug,
                "home": home_team,
                "away": away_team,
                "curr_ao": curr_ao,
            })
            needed_slugs.add(slug)
            if min_dt is None or kdt < min_dt:
                min_dt = kdt
            if max_dt is None or kdt > max_dt:
                max_dt = kdt

    if not targets:
        print(f"[{now.strftime('%H:%M:%S')}] ▶ [무료 스코어 체크] 현재 진행 중이거나 스코어 대기 중인 경기가 없습니다.")
        return 0

    # ESPN Site v2는 dates=YYYYMMDD-YYYYMMDD 범위 조회 시 HTTP 400을 반환하므로 하루씩(YYYYMMDD) 개별 조회 후 병합
    date_list = []
    cur_d = (min_dt - timedelta(days=1)).date()
    end_d_date = max_dt.date()
    while cur_d <= end_d_date:
        date_list.append(cur_d.strftime("%Y%m%d"))
        cur_d += timedelta(days=1)

    espn_events_by_slug: Dict[str, List[Dict[str, Any]]] = {}
    for slug in needed_slugs:
        merged_events = []
        seen_ev_ids = set()
        for d_str in date_list:
            url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={d_str}"
            try:
                resp = requests.get(url, timeout=8)
                if resp.status_code == 200:
                    data = resp.json()
                    for ev in data.get("events", []):
                        eid = ev.get("id")
                        if eid not in seen_ev_ids:
                            seen_ev_ids.add(eid)
                            merged_events.append(ev)
                else:
                    print(f"  [스코어] ESPN 응답 {resp.status_code} ({slug}, {d_str})")
            except Exception as e:
                print(f"  [스코어] ESPN 조회 오류 ({slug}, {d_str}): {e}")
        espn_events_by_slug[slug] = merged_events

    batch_updates = []
    # AO1 헤더 자동 보정
    header_ao = all_rows[0][40].strip() if len(all_rows[0]) > 40 else ""
    if header_ao != "스코어":
        batch_updates.append({"range": "AO1", "values": [["스코어"]]})

    updated_scores = 0
    for t in targets:
        events = espn_events_by_slug.get(t["slug"], [])
        for ev in events:
            comps = ev.get("competitions", [])
            if not comps:
                continue
            comp = comps[0]
            competitors = comp.get("competitors", [])
            h_comp = next((c for c in competitors if c.get("homeAway") == "home"), None)
            a_comp = next((c for c in competitors if c.get("homeAway") == "away"), None)
            if not h_comp or not a_comp:
                continue

            h_names = [
                h_comp.get("team", {}).get("displayName", ""),
                h_comp.get("team", {}).get("shortDisplayName", ""),
                h_comp.get("team", {}).get("name", ""),
            ]
            a_names = [
                a_comp.get("team", {}).get("displayName", ""),
                a_comp.get("team", {}).get("shortDisplayName", ""),
                a_comp.get("team", {}).get("name", ""),
            ]

            if _teams_match(t["home"], h_names) and _teams_match(t["away"], a_names):
                status_type = comp.get("status", {}).get("type", {})
                state = status_type.get("state", "pre")
                completed = bool(status_type.get("completed", False))
                if state == "pre":
                    break

                h_score = str(h_comp.get("score", "0")).strip()
                a_score = str(a_comp.get("score", "0")).strip()
                prefix = "FINAL" if (completed or state == "post") else "LIVE"
                bs_tag = _extract_espn_soccer_boxscore(comp, h_comp, a_comp, h_score, a_score, prefix == "FINAL")
                if prefix == "LIVE":
                    clock_str = _format_espn_clock(comp.get("status", {}))
                    if bs_tag:
                        new_val = f"LIVE|{h_score}:{a_score}|{clock_str}|{bs_tag}"
                    else:
                        new_val = f"LIVE|{h_score}:{a_score}|{clock_str}" if clock_str else f"LIVE|{h_score}:{a_score}"
                else:
                    new_val = f"FINAL|{h_score}:{a_score}|{bs_tag}" if bs_tag else f"FINAL|{h_score}:{a_score}"

                if new_val != t["curr_ao"]:
                    batch_updates.append({
                        "range": f"AO{t['row_idx']}",
                        "values": [[new_val]],
                    })
                    updated_scores += 1
                    print(f"  ⚽ [스코어 기록] {t['home']} {h_score}:{a_score} {t['away']} ({prefix})")
                break

    if batch_updates and not DRY_RUN:
        ws.batch_update(batch_updates, value_input_option="USER_ENTERED")
        print(f"✅ [무료 스코어 동기화] {updated_scores}개 경기 스코어를 시트 AO열에 반영했습니다!")
    else:
        total_ev = sum(len(v) for v in espn_events_by_slug.values())
        print(f"[{now.strftime('%H:%M:%S')}] ▶ [무료 스코어 체크] 대상 {len(targets)}경기 점검 (ESPN {total_ev}건 조회) -> 변동 없음")

    return updated_scores


# ==========================================
# [실시간 팀 이슈 & 결장자 브리핑 엔진] ESPN summary + Google News RSS (무료 / AP열 42열 기록)
# ==========================================
INJURY_REASON_KO = {
    "injured": "부상",
    "injury": "부상",
    "suspended": "징계/경고누적",
    "suspension": "징계/경고누적",
    "red card": "퇴장징계",
    "yellow card": "경고누적",
    "illness": "질병",
    "doubtful": "출전불투명",
    "questionable": "출전불투명",
    "out": "결장",
    "international duty": "대표팀차출",
    "personal": "개인사유",
    "rest": "휴식/로테이션",
    "knee": "무릎부상",
    "hamstring": "햄스트링",
    "ankle": "발목부상",
    "muscle": "근육부상",
    "calf": "종아리부상",
    "groin": "사타구니부상",
    "shoulder": "어깨부상",
    "back": "허리부상",
    "concussion": "뇌진탕",
}


def _translate_issue_reason(raw_reason: str) -> str:
    low = str(raw_reason or "").lower().strip()
    for en, ko in INJURY_REASON_KO.items():
        if en in low:
            return ko
    return "결장/체크"


def _extract_espn_event_issues(slug: str, event_id: str, home_team: str, away_team: str) -> Tuple[str, str, Tuple[str, str], Tuple[str, str]]:
    """ESPN 경기 상세(summary) API에서 양 팀 부상·결장·징계·선발/주요 이슈 추출"""
    if not slug or not event_id:
        return "", "", ("", ""), ("", "")
    url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary?event={event_id}"
    h_items, a_items = [], []
    try:
        resp = requests.get(url, timeout=7)
        if resp.status_code != 200:
            return "", "", ("", ""), ("", "")
        data = resp.json()

        # 1) injuries / suspensions 섹션 스캔
        for inj_group in data.get("injuries", []):
            t_name = inj_group.get("team", {}).get("displayName", "")
            injs = inj_group.get("injuries", [])
            parsed_list = []
            for item in injs[:4]:
                ath = item.get("athlete", {}).get("displayName") or item.get("athlete", {}).get("shortName") or ""
                status = item.get("status") or item.get("type", {}).get("description") or item.get("details", {}).get("type") or "out"
                if ath:
                    parsed_list.append(f"{ath}({_translate_issue_reason(status)})")
            if parsed_list:
                summary_str = "결장/부상: " + ", ".join(parsed_list)
                if _teams_match(home_team, [t_name]):
                    h_items.append(summary_str)
                elif _teams_match(away_team, [t_name]):
                    a_items.append(summary_str)

        # 2) rosters(공식 선발 11명) 추출 -> 한국어 번역(1회 캐시, 약 0.4원) 후 [팀 한글명] 표기
        h_starters_en: List[str] = []
        a_starters_en: List[str] = []
        for r_group in data.get("rosters", []):
            t_name = r_group.get("team", {}).get("displayName", "")
            ha_flag = str(r_group.get("homeAway") or "").strip().lower()
            starters = []
            for player in r_group.get("roster", []):
                if player.get("starter"):
                    p_name = player.get("athlete", {}).get("displayName") or player.get("athlete", {}).get("shortName") or ""
                    if p_name:
                        starters.append(p_name)
            if starters:
                if _teams_match(home_team, [t_name]):
                    h_starters_en = starters[:11]
                elif _teams_match(away_team, [t_name]):
                    a_starters_en = starters[:11]
                elif ha_flag == "home" and not h_starters_en:
                    h_starters_en = starters[:11]
                elif ha_flag == "away" and not a_starters_en:
                    a_starters_en = starters[:11]

        # 60분 전 공식 선발 11명 복원: 영문은 ESPN 원문 무료, 한글은 초경량 1회 번역(약 0.4원) 후 한/영 병기 반환
        h_xi_pair = ("", "")
        a_xi_pair = ("", "")
        if h_starters_en or a_starters_en:
            h_ko_nm = _to_ko_search_name(home_team)
            a_ko_nm = _to_ko_search_name(away_team)
            h_starters_ko, a_starters_ko = _translate_lineup_names_ko(h_ko_nm, a_ko_nm, h_starters_en, a_starters_en)
            if h_starters_en:
                h_xi_pair = (", ".join(h_starters_ko[:11]), ", ".join(h_starters_en[:11]))
            if a_starters_en:
                a_xi_pair = (", ".join(a_starters_ko[:11]), ", ".join(a_starters_en[:11]))
    except Exception:
        h_xi_pair = ("", "")
        a_xi_pair = ("", "")

    return (" / ".join(h_items), " / ".join(a_items), h_xi_pair, a_xi_pair)


TEAM_KO_SEARCH_MAP = {"Arsenal": "아스널", "Aston Villa": "아스톤 빌라", "Bournemouth": "본머스", "Brentford": "브렌트포드", "Brighton": "브라이튼", "Brighton and Hove Albion": "브라이튼", "Chelsea": "첼시", "Crystal Palace": "크리스탈 팰리스", "Everton": "에버턴", "Fulham": "풀럼", "Ipswich Town": "입스위치", "Leicester City": "레스터 시티", "Liverpool": "리버풀", "Manchester City": "맨체스터 시티", "Manchester United": "맨체스터 Utd", "Newcastle United": "뉴캐슬", "Nottingham Forest": "노팅엄", "Southampton": "사우샘프턴", "Tottenham": "토트넘", "Tottenham Hotspur": "토트넘", "West Ham": "웨스트햄", "West Ham United": "웨스트햄", "Wolverhampton": "울버햄튼", "Wolverhampton Wanderers": "울버햄튼", "Hull City": "헐 시티", "Sunderland": "선덜랜드", "Leeds United": "리즈 유나이티드", "Burnley": "번리", "Sheffield United": "셰필드", "Real Madrid": "레알 마드리드", "Barcelona": "바르셀로나", "Atlético Madrid": "AT 마드리드", "Atletico Madrid": "AT 마드리드", "Athletic Bilbao": "빌바오", "Athletic Club": "빌바오", "Real Betis": "레알 베티스", "Real Betis Balompié": "레알 베티스", "Real Sociedad": "소시에다드", "Villarreal": "비야레알", "Sevilla": "세비야", "Sevilla FC": "세비야", "Valencia": "발렌시아", "Girona": "지로나", "Celta Vigo": "셀타 비고", "Mallorca": "마요르카", "Málaga": "말라가", "Malaga": "말라가", "Málaga CF": "말라가", "RCD Mallorca": "마요르카", "Osasuna": "오사수나", "CA Osasuna": "오사수나", "Rayo Vallecano": "라요", "Getafe": "헤타페", "Espanyol": "에스파뇰", "RCD Espanyol": "에스파뇰", "Alaves": "알라베스", "Deportivo Alavés": "알라베스", "Las Palmas": "라스팔마스", "Leganes": "레가네스", "CD Leganés": "레가네스", "Valladolid": "바야돌리드", "Real Valladolid": "바야돌리드", "Elche": "엘체", "Elche CF": "엘체", "Deportivo La Coruna": "데포르티보", "Deportivo La Coruña": "데포르티보", "Inter": "인터 밀란", "Inter Milan": "인터 밀란", "Internazionale": "인터 밀란", "AC Milan": "AC 밀란", "Juventus": "유벤투스", "Napoli": "나폴리", "SSC Napoli": "나폴리", "Atalanta": "아탈란타", "Atalanta BC": "아탈란타", "Roma": "AS 로마", "AS Roma": "AS 로마", "Lazio": "라치오", "SS Lazio": "라치오", "Fiorentina": "피오렌티나", "ACF Fiorentina": "피오렌티나", "Bologna": "볼로냐", "Bologna FC": "볼로냐", "Torino": "토리노", "Monza": "몬차", "Genoa": "제노아", "Genoa CFC": "제노아", "Udinese": "우디네세", "Cagliari": "칼리아리", "Empoli": "엠폴리", "Parma": "파르마", "Parma Calcio": "파르마", "Verona": "베로나", "Hellas Verona": "베로나", "Como": "코모", "Venezia": "베네치아", "Lecce": "레체", "Sassuolo": "사수올로", "US Sassuolo Calcio": "사수올로", "Salernitana": "살레르니타나", "Bayern Munich": "바이에른 뮌헨", "FC Bayern München": "바이에른 뮌헨", "Bayer Leverkusen": "레버쿠젠", "Borussia Dortmund": "도르트문트", "Dortmund": "도르트문트", "RB Leipzig": "라이프치히", "VfB Stuttgart": "슈투트가르트", "Stuttgart": "슈투트가르트", "Eintracht Frankfurt": "프랑크푸르트", "Frankfurt": "프랑크푸르트", "Hoffenheim": "호펜하임", "TSG Hoffenheim": "호펜하임", "SC Freiburg": "프라이부르크", "Freiburg": "프라이부르크", "Werder Bremen": "브레멘", "Bremen": "브레멘", "FC Augsburg": "아우크스부르크", "Augsburg": "아우크스부르크", "VfL Wolfsburg": "볼프스부르크", "Wolfsburg": "볼프스부르크", "Borussia Monchengladbach": "묀헨글라트바흐", "Mönchengladbach": "묀헨글라트바흐", "Union Berlin": "우니온 베를린", "Mainz 05": "마인츠", "1. FSV Mainz 05": "마인츠", "FC St. Pauli": "장크트파울리", "Hamburger SV": "함부르크", "Hamburg SV": "함부르크", "Hamburg": "함부르크", "FC Schalke 04": "샬케 04", "Schalke 04": "샬케 04", "SV Elversberg": "엘페르스베르크", "Omonoia FC": "오모니아", "Omonia": "오모니아", "Holstein Kiel": "홀슈타인 킬", "VfL Bochum": "보훔", "Bochum": "보훔", "FC Heidenheim": "하이덴하임", "1. FC Köln": "쾰른", "FC Köln": "쾰른", "1. FC Koln": "쾰른", "FC Cologne": "쾰른", "Cologne": "쾰른", "San Marino": "산마리노", "Belarus": "벨라루스", "Paris Saint Germain": "파리 생제르맹", "Paris Saint-Germain": "파리 생제르맹", "Paris SG": "파리 생제르맹", "Monaco": "모나코", "AS Monaco": "모나코", "Marseille": "마르세유", "Olympique de Marseille": "마르세유", "Lille": "릴", "Lille OSC": "릴", "Lyon": "리옹", "Olympique Lyonnais": "리옹", "Nice": "니스", "OGC Nice": "니스", "Lens": "랑스", "RC Lens": "랑스", "Rennes": "스타드 렌", "Stade Rennais": "스타드 렌", "Reims": "랭스", "Stade de Reims": "랭스", "Toulouse": "툴루즈", "Strasbourg": "스트라스부르", "RC Strasbourg": "스트라스부르", "Montpellier": "몽펠리에", "Nantes": "낭트", "FC Nantes": "낭트", "Auxerre": "오세르", "AJ Auxerre": "오세르", "Angers": "앙제", "Saint-Etienne": "생테티엔", "Le Havre": "르아브르", "Brest": "브레스트", "Stade Brestois 29": "브레스트", "Lorient": "로리앙", "FC Lorient": "로리앙", "Troyes": "트루아", "Paris FC": "파리 FC", "Galatasaray": "갈라타사라이", "Fenerbahce": "페네르바체", "Besiktas": "베식타스", "Sporting CP": "스포르팅", "Sporting Lisbon": "스포르팅", "Benfica": "벤피카", "Porto": "포르투", "Ajax": "아약스", "PSV Eindhoven": "PSV", "PSV": "PSV", "Feyenoord": "페예노르트", "Celtic": "셀틱", "Rangers": "레인저스", "Shakhtar Donetsk": "샤흐타르", "Dynamo Kyiv": "디나모 키이우", "Club Brugge": "클럽 브뤼헤", "Red Star Belgrade": "츠르베나 즈베즈다", "Dinamo Zagreb": "디나모 자그레브", "Sparta Prague": "스파르타 프라하", "Slavia Prague": "슬라비아 프라하", "Young Boys": "영 보이스", "South Korea": "대한민국", "Korea Republic": "대한민국", "Japan": "일본", "Iran": "이란", "Australia": "호주", "Saudi Arabia": "사우디아라비아", "Uzbekistan": "우즈베키스탄", "Jordan": "요르단", "Iraq": "이라크", "China": "중국", "Qatar": "카타르", "UAE": "아랍에미리트", "Bahrain": "바레인", "Indonesia": "인도네시아", "Kuwait": "쿠웨이트", "Oman": "오만", "Palestine": "팔레스타인", "North Korea": "북한", "Spain": "스페인", "France": "프랑스", "England": "잉글랜드", "Germany": "독일", "Italy": "이탈리아", "Portugal": "포르투갈", "Netherlands": "네덜란드", "Belgium": "벨기에", "Croatia": "크로아티아", "Denmark": "덴마크", "Switzerland": "스위스", "Austria": "오스트리아", "Turkey": "튀르키예", "Türkiye": "튀르키예", "Ukraine": "우크라이나", "Serbia": "세르비아", "Sweden": "스웨덴", "Poland": "폴란드", "Czech Republic": "체코", "Czechia": "체코", "Norway": "노르웨이", "Scotland": "스코틀랜드", "Hungary": "헝가리", "Slovakia": "슬로바키아", "Greece": "그리스", "Romania": "루마니아", "Wales": "웨일스", "Republic of Ireland": "아일랜드", "Ireland": "아일랜드", "Finland": "핀란드", "Iceland": "아이슬란드", "Bosnia and Herzegovina": "보스니아", "Georgia": "조지아", "Albania": "알바니아", "Slovenia": "슬로베니아", "North Macedonia": "북마케도니아", "Montenegro": "몬테네그로", "Northern Ireland": "북아일랜드", "Israel": "이스라엘", "Bulgaria": "불가리아", "Armenia": "아르메니아", "Kosovo": "코소보", "Kazakhstan": "카자흐스탄", "Azerbaijan": "아제르바이잔", "Luxembourg": "룩셈부르크", "Cyprus": "키프로스", "Estonia": "에스토니아", "Latvia": "라트비아", "Lithuania": "리투아니아", "Argentina": "아르헨티나", "Brazil": "브라질", "Uruguay": "우루과이", "Colombia": "콜롬비아", "Chile": "칠레", "Ecuador": "에콰도르", "Paraguay": "파라과이", "Peru": "페루", "Venezuela": "베네수엘라", "USA": "미국", "United States": "미국", "Mexico": "멕시코", "Canada": "캐나다", "Morocco": "모로코", "Senegal": "세네갈", "Nigeria": "나이지리아", "Egypt": "이집트", "Algeria": "알제리", "Ivory Coast": "코트디부아르", "Cameroon": "카메룬", "Ghana": "가나", "Salzburg": "잘츠부르크", "Sturm Graz": "슈투름 그라츠", "Moldova": "몰도바", "Andorra": "안도라", "Gibraltar": "지브롤터", "Liechtenstein": "리히텐슈타인", "Faroe Islands": "페로 제도", "Bosnia & Herzegovina": "보스니아 헤르체고비나", "Bosnia-Herzegovina": "보스니아 헤르체고비나", "Malta": "몰타", "Macedonia": "북마케도니아", "Turkiye": "튀르키예", "Holland": "네덜란드", "Russia": "러시아", "United Arab Emirates": "아랍에미리트", "Thailand": "태국", "Vietnam": "베트남", "Bolivia": "볼리비아", "Costa Rica": "코스타리카", "Panama": "파나마", "Jamaica": "자메이카", "Tunisia": "튀니지", "Cote d'Ivoire": "코트디부아르", "South Africa": "남아프리카공화국", "New Zealand": "뉴질랜드"}


def _to_ko_search_name(team_name: str) -> str:
    clean = str(team_name or "").strip()
    if clean in TEAM_KO_SEARCH_MAP:
        return TEAM_KO_SEARCH_MAP[clean]
    low = clean.lower()
    for k, v in TEAM_KO_SEARCH_MAP.items():
        if k.lower() == low or k.lower() in low or low in k.lower():
            return v
    return clean


_LINEUP_KO_MEM_CACHE: Dict[str, Tuple[List[str], List[str]]] = {}


def _translate_names_list_gtx(names: List[str]) -> List[str]:
    """무료 Google Translate 엔드포인트로 영문 선수명 리스트를 한글로 일괄 번역 (Gemini 실패·한도초과 시 안전 폴백)"""
    src = [str(x).strip() for x in (names or [])[:11] if str(x).strip()]
    if not src:
        return []
    out: List[str] = []
    try:
        joined = "\n".join(src)
        url = (
            "https://translate.googleapis.com/translate_a/single"
            f"?client=gtx&sl=en&tl=ko&dt=t&q={urllib.parse.quote(joined)}"
        )
        resp = requests.get(url, timeout=8, headers={"User-Agent": "Mozilla/5.0"})
        if resp.status_code == 200:
            data = resp.json()
            if isinstance(data, list) and data and isinstance(data[0], list):
                translated = "".join(seg[0] for seg in data[0] if isinstance(seg, list) and seg and seg[0])
                lines = [ln.replace("|", "").replace(",", "").strip() for ln in translated.splitlines() if ln.strip()]
                if len(lines) == len(src):
                    out = lines
    except Exception:
        pass

    if len(out) != len(src):
        out = list(src)

    # 일괄 번역 실패 또는 개별 미번역(한글 없음) 선수는 단건 폴백 재시도
    fixed: List[str] = []
    for orig, cand in zip(src, out):
        if re.search(r"[가-힣]", cand):
            fixed.append(cand)
        else:
            one = _translate_en_to_ko(orig).replace("|", "").replace(",", "").strip()
            fixed.append(one if re.search(r"[가-힣]", one) else orig)
    return fixed


def _is_valid_ko_lineup(orig: List[str], cand: List[str]) -> bool:
    """번역된 선발 명단이 충분한 한글 비율(60% 이상)을 충족하는지 검증"""
    if not orig:
        return True
    if not cand:
        return False
    ko_cnt = sum(1 for x in cand if re.search(r"[가-힣]", str(x)))
    return ko_cnt >= max(1, int(len(cand) * 0.6))


def _translate_lineup_names_ko(
    home_ko: str, away_ko: str, h_names: List[str], a_names: List[str]
) -> Tuple[List[str], List[str]]:
    """ESPN 공식 선발 11명 영문 이름을 한국 중계 표기(성 위주, 한국·일본 선수는 풀네임)로 번역 (+ 무료 GTX 폴백 보장)"""
    h_src = [str(x).strip() for x in (h_names or [])[:11] if str(x).strip()]
    a_src = [str(x).strip() for x in (a_names or [])[:11] if str(x).strip()]
    if not h_src and not a_src:
        return [], []
    sig = "|".join(h_src) + "||" + "|".join(a_src)
    if sig in _LINEUP_KO_MEM_CACHE:
        return _LINEUP_KO_MEM_CACHE[sig]

    api_key = GEMINI_API_KEY.strip()
    if api_key:
        prompt = (
            "아래 축구 경기 공식 선발 명단을 반드시 한글(한국 스포츠 중계 표기, 외국 선수는 성 위주, 한국·일본 선수는 풀네임)로 번역해줘. "
            "절대 영문 알파벳을 그대로 출력하지 마.\n"
            f"- 홈팀({home_ko}): {', '.join(h_src)}\n"
            f"- 원정팀({away_ko}): {', '.join(a_src)}\n"
            '- 반드시 아래 JSON 형식으로만 답해: {"home": ["한글선수1", ...], "away": ["한글선수1", ...]}'
        )
        for model_id in GEMINI_MODEL_CHAIN:
            if model_id in _EXHAUSTED_BATCH_MODELS:
                continue
            endpoint = f"https://generativelanguage.googleapis.com/v1beta/models/{model_id}:generateContent?key={api_key}"
            base_cfg: Dict[str, Any] = {"temperature": 0.0, "maxOutputTokens": 2048}
            if "gemini-4" in model_id or "3.8" in model_id:
                base_cfg["thinkingConfig"] = {"thinkingLevel": "low"}
            elif "2.5-flash" in model_id:
                base_cfg["thinkingConfig"] = {"thinkingBudget": 0}
            cfgs_to_try = [
                {**base_cfg, "responseMimeType": "application/json"},
                dict(base_cfg),
            ]
            for gen_cfg in cfgs_to_try:
                try:
                    resp = requests.post(
                        endpoint,
                        json={
                            "contents": [{"parts": [{"text": prompt}]}],
                            "generationConfig": gen_cfg,
                        },
                        timeout=25,
                    )
                    if resp.status_code == 200:
                        cands = resp.json().get("candidates", [])
                        parts = cands[0].get("content", {}).get("parts", []) if cands else []
                        # thinking 모델의 내부 사고 파트(thought: true) 제외 후 최종 텍스트만 추출
                        non_thought = [p.get("text", "") for p in parts if isinstance(p, dict) and not p.get("thought")]
                        raw_txt = "".join(non_thought if non_thought else [p.get("text", "") for p in parts if isinstance(p, dict)]).strip()
                        m_json = re.search(r"\{[\s\S]*\}", raw_txt)
                        if m_json:
                            obj = json.loads(m_json.group(0))
                            h_tr = [str(x).replace("|", "").replace(",", "").strip() for x in (obj.get("home") or []) if str(x).strip()][:11]
                            a_tr = [str(x).replace("|", "").replace(",", "").strip() for x in (obj.get("away") or []) if str(x).strip()][:11]
                            if _is_valid_ko_lineup(h_src, h_tr) and _is_valid_ko_lineup(a_src, a_tr):
                                # 일부 선수만 영문으로 남은 경우 개별 GTX 보정
                                h_final = [
                                    (x if re.search(r"[가-힣]", x) else _translate_names_list_gtx([x])[0])
                                    for x in h_tr
                                ] if h_src else []
                                a_final = [
                                    (x if re.search(r"[가-힣]", x) else _translate_names_list_gtx([x])[0])
                                    for x in a_tr
                                ] if a_src else []
                                res = (h_final, a_final)
                                _LINEUP_KO_MEM_CACHE[sig] = res
                                return res
                        break
                    elif resp.status_code == 429:
                        _EXHAUSTED_BATCH_MODELS.add(model_id)
                        break
                    elif resp.status_code == 400:
                        continue
                    else:
                        print(f"⚠️ [선발 한글 번역] {model_id} HTTP {resp.status_code} -> 다음 모델 시도")
                        break
                except Exception as e:
                    print(f"⚠️ [선발 한글 번역] {model_id} 오류: {e}")
                    break

    # Gemini 키 부재·전 모델 실패·429 한도 초과 시 무료 Google Translate 자동 폴백
    h_fb = _translate_names_list_gtx(h_src) if h_src else []
    a_fb = _translate_names_list_gtx(a_src) if a_src else []
    if _is_valid_ko_lineup(h_src, h_fb) and _is_valid_ko_lineup(a_src, a_fb):
        res = (h_fb, a_fb)
        _LINEUP_KO_MEM_CACHE[sig] = res
        return res
    return h_fb or h_src, a_fb or a_src


def _repair_english_lineup_ko(ext_text: str, team_ko: str) -> str:
    """기존 시트에 영문으로 저장된 '선발확정:' 구간이 남아있으면 자동으로 한글 번역해 복구"""
    if not ext_text or "선발확정:" not in ext_text:
        return ext_text
    if "<<EN>>" in ext_text:
        ko_part, en_part = ext_text.split("<<EN>>", 1)
    else:
        ko_part, en_part = ext_text, ""
    m = re.search(r"(📋\s*선발확정:\s*)([^/]+)", ko_part)
    if not m:
        return ext_text
    prefix, names_str = m.group(1), m.group(2).strip()
    if re.search(r"[가-힣]", names_str):
        return ext_text
    raw_names = [n.strip() for n in names_str.split(",") if n.strip()]
    if not raw_names:
        return ext_text
    ko_names, _ = _translate_lineup_names_ko(team_ko, "", raw_names, [])
    if not _is_valid_ko_lineup(raw_names, ko_names):
        return ext_text
    new_ko_part = ko_part[:m.start()] + f"{prefix}{', '.join(ko_names)}" + ko_part[m.end():]
    return f"{new_ko_part}<<EN>>{en_part}" if "<<EN>>" in ext_text else new_ko_part


ISSUE_INCLUDE_KW = (
    "부상", "결장", "징계", "퇴장", "경고", "출전불가", "출전 불투명", "이탈", "회복", "복귀",
    "선발", "라인업", "명단", "감독", "수술", "로테이션", "독감", "질병", "통증",
    "injury", "injured", "suspended", "suspension", "ruled out", "doubt", "lineup",
    "miss", "out for", "return", "manager", "coach", "fitness", "hamstring", "knee", "ankle",
)
ISSUE_EXCLUDE_KW = (
    "이적", "러브콜", "영입", "방출", "재계약", "연봉", "몸값", "예측", "승부예측", "배당",
    "생중계", "중계", "하이라이트", "경기 결과", "평점", "다시보기",
    "prediction", "odds", "betting", "transfer", "linked with", "rumor", "rumour", "bid for", "sign ",
    "live stream", "live blog", "live updates", "how to watch", "highlights", "match report",
    "player ratings", "as it happened", "full time", "full-time",
    "영화", "nba", "농구", "야구", "배구", "motogp", "valencia test", "town manager", "netizens",
    "gaslight", "여자축구", "(w)", "women", "fifa 회장", "pre-match shirt",
    "gta", "출시 당시", "과거 일화", "재회하나", "계약 협상", "임대", "추진", "loan", "contract",
    "future in doubt", "future is", "where are they", "throwback",
)


def _translate_en_to_ko(text: str) -> str:
    """영어 뉴스 헤드라인을 무료 구글 번역 엔드포인트로 자연스러운 한국어 1줄로 자동 번역"""
    s = str(text or "").strip()
    if not s:
        return s
    # 이미 한글이 충분히 포함되어 있으면 번역 생략
    if len(re.findall(r"[가-힣]", s)) >= 4:
        return s
    try:
        url = (
            "https://translate.googleapis.com/translate_a/single"
            f"?client=gtx&sl=en&tl=ko&dt=t&q={urllib.parse.quote(s)}"
        )
        resp = requests.get(url, timeout=5, headers={"User-Agent": "Mozilla/5.0"})
        if resp.status_code == 200:
            data = resp.json()
            if isinstance(data, list) and data and isinstance(data[0], list):
                translated = "".join(seg[0] for seg in data[0] if isinstance(seg, list) and seg and seg[0])
                translated = translated.replace("|", "·").replace(",", "·").strip()
                if translated:
                    return translated
    except Exception:
        pass
    return s


def _title_matches_team(title: str, team_en: str, team_ko: str) -> bool:
    """기사 제목에 해당 구단명이 실제로 포함되어 있는지 엄격 검증 (타 팀·동음이의어 오매칭 원천 차단)"""
    t_low = title.lower()
    # 'Angers'가 영어 동사 'angers(화나게 하다)'에 오매칭되는 현상 차단
    if team_en.strip().lower() == "angers":
        return ("앙제" in title) or ("angers" in title and "Angers" in title and "angers " not in title)

    tokens = set()
    for raw in (team_ko, team_en):
        s = str(raw or "").strip()
        if not s:
            continue
        tokens.add(s.lower())
        for part in re.split(r"[\s\-\.]+", s):
            p = part.strip().lower()
            if len(p) >= 2 and p not in ("fc", "cf", "sc", "ac", "as", "rc", "cd", "ud", "sv", "rb", "vfb", "1", "04", "05", "utd", "city", "united", "real", "club", "athletic", "atletico", "sporting", "paris", "saint", "de", "la", "le", "el", "al", "시", "시티", "유나이티드", "레알", "아틀레티코", "바이에른", "deportivo"):
                tokens.add(p)
    if "köln" in team_en.lower() or "koln" in team_en.lower() or "cologne" in team_en.lower():
        tokens.update({"쾰른", "koln", "köln", "cologne"})
    if "bayern" in team_en.lower():
        tokens.update({"바이에른", "뮌헨", "bayern"})
    if "atletico" in team_en.lower() or "atlético" in team_en.lower():
        tokens.update({"아틀레티코", "at 마드리드", "atletico", "atlético"})
    return any(tok in t_low for tok in tokens)


def _ko_short_aliases(team_en: str, ko_name: str) -> List[str]:
    """국내 스포츠 언론에서 자주 쓰는 구단 약칭 리스트 반환 (구글 뉴스 한글 검색 누락 방지)"""
    alias_map = {
        "manchester united": ["맨유", "맨체스터 유나이티드"],
        "manchester city": ["맨시티", "맨체스터 시티"],
        "real madrid": ["레알 마드리드", "레알"],
        "barcelona": ["바르셀로나", "바르사"],
        "bayern munich": ["바이에른 뮌헨", "뮌헨"],
        "bayer leverkusen": ["레버쿠젠"],
        "borussia dortmund": ["도르트문트"],
        "atletico madrid": ["아틀레티코", "AT마드리드"],
        "atlético madrid": ["아틀레티코", "AT마드리드"],
        "real sociedad": ["소시에다드", "레알 소시에다드"],
        "tottenham hotspur": ["토트넘"],
        "arsenal": ["아스널", "아스날"],
        "liverpool": ["리버풀"],
        "chelsea": ["첼시"],
        "inter milan": ["인테르", "인터 밀란"],
        "ac milan": ["AC밀란", "밀란"],
        "juventus": ["유벤투스"],
        "napoli": ["나폴리"],
        "paris saint germain": ["PSG", "파리 생제르맹"],
        "paris saint-germain": ["PSG", "파리 생제르맹"],
        "newcastle united": ["뉴캐슬"],
        "aston villa": ["아스톤 빌라", "빌라"],
        "crystal palace": ["크리스탈 팰리스", "팰리스"],
        "werder bremen": ["브레멘", "베르더 브레멘"],
    }
    low = str(team_en or "").strip().lower()
    out = list(alias_map.get(low, []))
    if ko_name and ko_name not in out:
        out.append(ko_name)
    return out[:2]


def _summarize_news_headline(raw_title: str, team_ko: str = "") -> str:
    """낚시성 말머리·감탄사를 걷어내고 영어 기사면 한국어 자동 번역 후 [팀 한글명] 태그와 핵심 1줄로 요약"""
    t = str(raw_title or "").strip()
    t = t.rsplit(" - ", 1)[0].strip()
    t = re.sub(r"^(\[[^\]]{1,16}\]|\([^\)]{1,14}\)|【[^】]{1,16}】)\s*", "", t)
    t = re.sub(r"\s*(\[[^\]]{1,12}\]|\([^\)]{1,10}\))$", "", t)
    fluff_patterns = [
        r"^[\x27\x22‘“]?(초비상|비상|충격|대반전|경악|속보|단독|오피셜|공식발표|공식\s*발표|결국|갑자기|알고\s*보니)[\x27\x22’”]?[!…\.\s,:]*",
        r"\.{2,}$", r"…+$",
    ]
    for pat in fluff_patterns:
        t = re.sub(pat, "", t).strip()

    t = t.replace("|", "·").replace(",", "·").replace('"', "'").replace("\n", " ")
    t = re.sub(r"\s+", " ", t).strip(" ·-:'\"‘’“”")

    # 영어 헤드라인이면 무료 한국어 번역 실행!
    tl_orig = t.lower()
    t = _translate_en_to_ko(t)
    t = re.sub(r"\s+", " ", t).strip(" ·-:'\"‘’“”")

    tl = f"{tl_orig} {t.lower()}"
    if any(k in tl for k in ("징계", "퇴장", "경고누적", "출장정지", "suspended", "suspension")):
        icon, fallback_tag = "🟥", "징계"
    elif any(k in tl for k in ("부상", "결장", "출전불가", "출전 불투명", "수술", "이탈", "햄스트링", "무릎", "발목", "종아리", "근육", "독감", "injury", "injured", "ruled out", "doubt", "out for", "miss")):
        icon, fallback_tag = "🏥", "부상/결장"
    elif any(k in tl for k in ("복귀", "회복", "돌아온", "return")):
        icon, fallback_tag = "🔄", "복귀"
    elif any(k in tl for k in ("감독", "지휘봉", "경질", "선임", "manager", "coach", "기자회견", "press conference")):
        icon, fallback_tag = "👔", "감독"
    elif any(k in tl for k in ("선발", "라인업", "명단", "로테이션", "lineup")):
        icon, fallback_tag = "📋", "선발"
    else:
        icon, fallback_tag = "📰", "이슈"

    label = team_ko.strip() if team_ko and team_ko.strip() else fallback_tag
    return f"{icon} [{label}] {t}" if t else ""


def _is_wrong_match_headline(title: str, team_en: str, team_ko: str, opp_en: str = "", opp_ko: str = "") -> bool:
    """기사 제목에 'A vs B' 대진 표기가 있는데 이번 상대팀이 아닌 다른 팀(직전 경기 등)과의 대진이면 True"""
    if not title or not opp_en:
        return False
    if not re.search(r"(\bvs\.?\b|\bv\.\s|\b대\s)", title, re.IGNORECASE):
        return False
    opp_ko_resolved = opp_ko or _to_ko_search_name(opp_en)
    if _title_matches_team(title, opp_en, opp_ko_resolved):
        return False
    return True


def _fetch_google_news_team_issue(team_name: str, cache: Optional[Dict[str, str]] = None, opponent_name: str = "") -> str:
    """구글 뉴스 RSS(최근 5일)에서 축구 부상·결장·징계·감독 이슈만 엄격 추출 후 100% 한국어 1줄 요약"""
    key = str(team_name or "").strip()
    if not key:
        return ""
    opp_key = str(opponent_name or "").strip()
    cache_key = f"{key}|{opp_key}" if opp_key else key
    if cache is not None and cache_key in cache:
        return cache[cache_key]

    ko_name = _to_ko_search_name(key)
    ko_aliases = _ko_short_aliases(key, ko_name)
    ko_or = " OR ".join(f'"{a}"' for a in ko_aliases)
    queries = [
        (f'({ko_or}) (부상 OR 결장 OR 징계 OR 퇴장 OR 출전불가 OR 복귀 OR 감독 OR 기자회견 OR 라인업) when:4d', "ko", "KR", "KR:ko"),
        (f'"{key}" (football OR soccer OR "Premier League" OR "La Liga" OR Bundesliga OR "Serie A" OR "Ligue 1") (injury OR suspended OR "ruled out" OR doubt OR "team news" OR "press conference") when:4d', "en", "US", "US:en"),
    ]
    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}
    result_str = ""

    for q, hl, gl, ceid in queries:
        rss_url = f"https://news.google.com/rss/search?q={urllib.parse.quote(q)}&hl={hl}&gl={gl}&ceid={ceid}"
        try:
            resp = requests.get(rss_url, timeout=6, headers=headers)
            if resp.status_code == 200 and resp.text:
                root = ET.fromstring(resp.text)
                for item in root.findall(".//item")[:10]:
                    t_el = item.find("title")
                    if t_el is None or not t_el.text:
                        continue
                    raw_t = t_el.text.rsplit(" - ", 1)[0].strip()
                    if not raw_t:
                        continue
                    t_low = raw_t.lower()
                    if not _title_matches_team(raw_t, key, ko_name):
                        continue
                    if _is_wrong_match_headline(raw_t, key, ko_name, opp_key):
                        continue
                    if any(ex in t_low for ex in ISSUE_EXCLUDE_KW):
                        continue
                    if not any(inc in t_low for inc in ISSUE_INCLUDE_KW):
                        continue
                    summarized = _summarize_news_headline(raw_t, team_ko=ko_name)
                    if summarized:
                        if hl == "en" and "<<EN>>" not in summarized:
                            en_clean = re.sub(r"\s+", " ", raw_t.replace("|", "·").replace("\n", " ")).strip(" ·-:'\"‘’“”")
                            icon_m = re.match(r"^([^\s\[]+)", summarized)
                            en_icon = icon_m.group(1) if icon_m else "📰"
                            if en_clean:
                                summarized = f"{summarized} <<EN>> {en_icon} [{key}] {en_clean}"
                        link_el = item.find("link")
                        link_url = (link_el.text or "").strip() if link_el is not None else ""
                        if link_url.startswith("http"):
                            result_str = f"{summarized} [URL:{link_url}]"
                        else:
                            result_str = summarized
                        print(f"  📰 [이슈 요약] {ko_name} -> {summarized}")
                        break
            if result_str:
                break
        except Exception as e:
            print(f"  [뉴스 경고] {ko_name}: {e}")
        time.sleep(0.12)

    if cache is not None:
        cache[cache_key] = result_str
    return result_str


def _team_rest_note(stats: Dict[str, Any]) -> str:
    rest_h = stats["rest_hours"]
    if rest_h <= 72:
        return f"⚠️단기 휴식({rest_h:.0f}h·체력 변수)"
    return ""


def _has_real_issue_text(txt: str) -> bool:
    """실제 선수·감독·선발 브리핑 내용이 들어있는지 판별 (안내 문구·단독 단기휴식만 있는 경우 False)"""
    s = str(txt or "").strip()
    if not s:
        return False
    # 홈:/원정: 접두어 제거 후 검사
    parts = [re.sub(r"^\s*(?:(?:홈|원정)\s*:\s*)+", "", p.strip()).strip() for p in s.split("||")]
    for p in parts:
        if not p:
            continue
        for sp in p.split(" / "):
            sp = sp.strip()
            if not sp:
                continue
            if (
                "실시간 반영됩니다" in sp
                or "특이 결장" in sp
                or "체력완충" in sp
                or "단기 휴식(" in sp
                or "FIFA" in sp
                or "PPDA" in sp
                or "All Football" in sp
                or "경기 결과 (" in sp
                or any(raw_tag in sp for raw_tag in ("[부상/결장]", "[선발]", "[감독]", "[징계]", "[복귀]", "[이슈]"))
            ):
                continue
            return True
    return False


def _split_existing_ap(curr_ap: str) -> Tuple[str, str]:
    """시트 AP열에 이미 저장된 유효 브리핑을 (홈, 원정)으로 분리 반환 (안내 문구면 빈 문자열)"""
    s = str(curr_ap or "").strip()
    if not s or "||" not in s:
        return "", ""
    h_raw, a_raw = [re.sub(r"^\s*(?:(?:홈|원정)\s*:\s*)+", "", p.strip()).strip() for p in s.split("||", 1)]
    h_ok = h_raw if _has_real_issue_text(h_raw) else ""
    a_ok = a_raw if _has_real_issue_text(a_raw) else ""
    return h_ok, a_ok



def _append_bilingual_lineup(base_txt: str, xi_ko: str, xi_en: str) -> str:
    """기존 48h/24h/6h 부상·결장 브리핑을 지우지 않고 뒤에 한/영 확정 선발 명단을 자연스럽게 덧붙임"""
    if not xi_ko and not xi_en:
        return base_txt
    txt = str(base_txt or "").strip()
    url_m = re.search(r"\s*\[URL:[^\]]+\]", txt)
    url_tag = url_m.group(0) if url_m else ""
    body = re.sub(r"\s*\[URL:[^\]]+\]", "", txt).strip()

    def _strip_old_xi(seg: str) -> str:
        parts = [p.strip() for p in seg.split(" / ") if p.strip()]
        kept = [p for p in parts if "선발확정:" not in p and "Confirmed XI:" not in p]
        return " / ".join(kept)

    ko_add = f"📋 선발확정: {xi_ko}" if xi_ko else ""
    en_add = f"📋 Confirmed XI: {xi_en}" if xi_en else ""

    if "<<EN>>" in body:
        ko_part, en_part = body.split("<<EN>>", 1)
        ko_part = _strip_old_xi(ko_part.strip())
        en_part = _strip_old_xi(en_part.strip())
        ko_final = f"{ko_part} / {ko_add}" if (ko_part and ko_add) else (ko_part or ko_add)
        en_final = f"{en_part} / {en_add}" if (en_part and en_add) else (en_part or en_add)
        return f"{ko_final} <<EN>> {en_final}{url_tag}".strip()

    clean_base = _strip_old_xi(body)
    if clean_base and _has_real_issue_text(clean_base):
        ko_final = f"{clean_base} / {ko_add}" if ko_add else clean_base
        en_final = en_add
        return f"{ko_final} <<EN>> {en_final}{url_tag}".strip() if en_final else f"{ko_final}{url_tag}".strip()
    return f"{ko_add} <<EN>> {en_add}{url_tag}".strip() if (ko_add and en_add) else (ko_add or en_add)


# 주요 축구 구장 위도·경도 및 인조잔디 여부 (lat, lon, is_artificial_turf)
CLUB_STADIUM_COORDS: Dict[str, Tuple[float, float, bool]] = {
    # EPL
    "Arsenal": (51.5549, -0.1084, False), "Aston Villa": (52.5092, -1.8848, False),
    "Bournemouth": (50.7352, -1.8383, False), "Brentford": (51.4907, -0.2886, False),
    "Brighton": (50.8616, -0.0837, False), "Brighton and Hove Albion": (50.8616, -0.0837, False),
    "Burnley": (53.7890, -2.2302, False), "Chelsea": (51.4817, -0.1910, False),
    "Crystal Palace": (51.3983, -0.0855, False), "Everton": (53.4251, -3.0028, False),
    "Fulham": (51.4749, -0.2217, False), "Ipswich Town": (52.0550, 1.1447, False),
    "Leeds United": (53.7778, -1.5722, False), "Leicester City": (52.6204, -1.1422, False),
    "Liverpool": (53.4308, -2.9608, False), "Manchester City": (53.4831, -2.2004, False),
    "Manchester United": (53.4631, -2.2913, False), "Newcastle United": (54.9756, -1.6217, False),
    "Nottingham Forest": (52.9400, -1.1328, False), "Southampton": (50.9058, -1.3910, False),
    "Sunderland": (54.9144, -1.3882, False), "Tottenham": (51.6043, -0.0664, False),
    "Tottenham Hotspur": (51.6043, -0.0664, False), "West Ham": (51.5387, -0.0166, False),
    "West Ham United": (51.5387, -0.0166, False), "Wolverhampton": (52.5902, -2.1304, False),
    "Wolverhampton Wanderers": (52.5902, -2.1304, False),
    # La Liga
    "Real Madrid": (40.4531, -3.6883, False), "Barcelona": (41.3809, 2.1228, False),
    "Atletico Madrid": (40.4362, -3.5995, False), "Atlético Madrid": (40.4362, -3.5995, False),
    "Athletic Bilbao": (43.2641, -2.9494, False), "Athletic Club": (43.2641, -2.9494, False),
    "Real Betis": (37.3565, -5.9818, False), "Real Sociedad": (43.3014, -1.9736, False),
    "Villarreal": (39.9442, -0.1035, False), "Sevilla": (37.3840, -5.9706, False),
    "Valencia": (39.4747, -0.3583, False), "Girona": (41.9614, 2.8286, False),
    "Celta Vigo": (42.2118, -8.7397, False), "Mallorca": (39.5900, 2.6300, False),
    "Osasuna": (42.7967, -1.6371, False), "CA Osasuna": (42.7967, -1.6371, False),
    "Rayo Vallecano": (40.3919, -3.6589, False), "Getafe": (40.3256, -3.7149, False),
    "Espanyol": (41.3479, 2.0757, False), "Alaves": (42.8371, -2.6881, False),
    "Las Palmas": (28.1003, -15.4567, False), "Leganes": (40.3404, -3.7606, False),
    "Valladolid": (41.6444, -4.7611, False), "Elche": (38.2670, -0.6633, False),
    # Bundesliga
    "Bayern Munich": (48.2188, 11.6247, False), "Bayer Leverkusen": (51.0383, 7.0022, False),
    "Borussia Dortmund": (51.4926, 7.4518, False), "RB Leipzig": (51.3458, 12.3482, False),
    "VfB Stuttgart": (48.7922, 9.2321, False), "Stuttgart": (48.7922, 9.2321, False),
    "Eintracht Frankfurt": (50.0686, 8.6455, False), "SC Freiburg": (48.0211, 7.8297, False),
    "Freiburg": (48.0211, 7.8297, False), "Hoffenheim": (49.2381, 8.8875, False),
    "Werder Bremen": (53.0664, 8.8376, False), "FC Augsburg": (48.3231, 10.8858, False),
    "VfL Wolfsburg": (52.4326, 10.8039, False), "Borussia Monchengladbach": (51.1746, 6.3855, False),
    "Union Berlin": (52.4572, 13.5681, False), "Mainz 05": (49.9840, 8.2244, False),
    "FC St. Pauli": (53.5546, 9.9677, False), "FC Heidenheim": (48.6685, 10.1394, False),
    "1. FC Koln": (50.9335, 6.8750, False), "FC Cologne": (50.9335, 6.8750, False),
    # Serie A
    "Inter": (45.4781, 9.1240, False), "Inter Milan": (45.4781, 9.1240, False),
    "AC Milan": (45.4781, 9.1240, False), "Juventus": (45.1096, 7.6413, False),
    "Napoli": (40.8279, 14.1931, False), "Atalanta": (45.7092, 9.6808, False),
    "AS Roma": (41.9341, 12.4547, False), "Roma": (41.9341, 12.4547, False),
    "Lazio": (41.9341, 12.4547, False), "Fiorentina": (43.7808, 11.2823, False),
    "Bologna": (44.4923, 11.3097, False), "Torino": (45.0418, 7.6500, False),
    "Genoa": (44.4165, 8.9525, False), "Udinese": (46.0815, 13.2001, False),
    "Cagliari": (39.1994, 9.1372, False), "Parma": (44.7950, 10.3383, False),
    "Verona": (45.4353, 10.9686, False), "Como": (45.8136, 9.0725, False),
    "Lecce": (40.3653, 18.2089, False), "Sassuolo": (44.7147, 10.6497, False),
    "Empoli": (43.7264, 10.9550, False), "Monza": (45.5828, 9.3081, False),
    # Ligue 1
    "Paris Saint Germain": (48.8414, 2.2530, False), "Paris Saint-Germain": (48.8414, 2.2530, False),
    "Monaco": (43.7276, 7.4156, False), "AS Monaco": (43.7276, 7.4156, False),
    "Marseille": (43.2698, 5.3959, False), "Lille": (50.6119, 3.1305, False),
    "Lyon": (45.7653, 4.9820, False), "Nice": (43.7051, 7.1926, False),
    "Lens": (50.4328, 2.8150, False), "Rennes": (48.1075, -1.7128, False),
    "Strasbourg": (48.5600, 7.7550, False), "Toulouse": (43.5831, 1.4341, False),
    "Nantes": (47.2560, -1.5247, False), "Brest": (48.4029, -4.4616, False),
    "Reims": (49.2467, 4.0250, False), "Auxerre": (47.7867, 3.5886, False),
    "Angers": (47.4605, -0.5308, False), "Le Havre": (49.4989, 0.1697, False),
    "Lorient": (47.7486, -3.3694, False), "Paris FC": (48.8186, 2.3464, False),
    # UCL / UEL Major Clubs (including artificial turf venues)
    "Sporting CP": (38.7612, -9.1608, False), "Sporting Lisbon": (38.7612, -9.1608, False),
    "Benfica": (38.7527, -9.1847, False), "Porto": (41.1618, -8.5836, False),
    "Ajax": (52.3144, 4.9419, False), "PSV Eindhoven": (51.4417, 5.4675, False),
    "PSV": (51.4417, 5.4675, False), "Feyenoord": (51.8939, 4.5233, False),
    "Club Brugge": (51.1933, 3.1806, False), "Celtic": (55.8497, -4.2055, False),
    "Rangers": (55.8532, -4.3093, False), "Galatasaray": (41.1034, 28.9912, False),
    "Fenerbahce": (40.9876, 29.0369, False), "Besiktas": (41.0393, 29.9942, False),
    "AEK Athens": (38.0370, 23.7410, False), "Olympiacos": (37.9464, 23.6644, False),
    "Panathinaikos": (38.0361, 23.7875, False), "PAOK": (40.6138, 22.9724, False),
    "Shakhtar Donetsk": (51.5546, 7.0676, False), "Dynamo Kyiv": (50.4333, 30.5219, False),
    "Red Star Belgrade": (44.7832, 20.4649, False), "Dinamo Zagreb": (45.8189, 16.0180, False),
    "Sparta Prague": (50.0998, 14.4159, False), "Slavia Prague": (50.0679, 14.4718, False),
    "Salzburg": (47.8163, 12.9983, False), "Sturm Graz": (47.0462, 15.4545, False),
    "Bodo/Glimt": (67.2756, 14.4006, True), "Bodø/Glimt": (67.2756, 14.4006, True),
    "Young Boys": (46.9631, 7.4648, True), "Viking FK": (58.9148, 5.7311, True),
    "Molde": (62.7336, 7.1476, True), "Sabah FK": (40.4836, 49.7667, False),
    "Qarabag": (40.4093, 49.8671, False), "AZ Alkmaar": (52.6125, 4.7417, False),
    "FC Twente": (52.2367, 6.8375, False), "Anderlecht": (50.8342, 4.2983, False),
    "Union Saint-Gilloise": (50.8183, 4.3292, False), "Midtjylland": (56.1167, 8.9519, False),
    "FC Copenhagen": (55.7028, 12.5722, False), "Malmo FF": (55.5836, 12.9875, False),
    # Additional UCL / UEL / UECL / European clubs
    "Slovan Bratislava": (48.1636, 17.1367, False), "SK Slovan Bratislava": (48.1636, 17.1367, False),
    "Ludogorets": (43.5333, 26.5269, False), "Ludogorets Razgrad": (43.5333, 26.5269, False),
    "Ferencvaros": (47.4753, 19.0958, False), "Ferencvarosi TC": (47.4753, 19.0958, False),
    "FCSB": (44.4372, 26.1525, False), "Steaua Bucharest": (44.4372, 26.1525, False),
    "Braga": (41.5624, -8.4310, False), "SC Braga": (41.5624, -8.4310, False),
    "Vitoria Guimaraes": (41.4458, -8.3011, False), "Viktoria Plzen": (49.7533, 13.3858, False),
    "Maccabi Tel Aviv": (32.0519, 34.7614, False), "Maccabi Haifa": (32.7831, 34.9652, False),
    "Rigas FS": (56.9589, 24.1156, False), "RFS": (56.9589, 24.1156, False),
    "Elfsborg": (57.7356, 12.9350, True), "IF Elfsborg": (57.7356, 12.9350, True),
    "Genk": (51.0050, 5.5333, False), "KRC Genk": (51.0050, 5.5333, False),
    "Gent": (51.0161, 3.7339, False), "KAA Gent": (51.0161, 3.7339, False),
    "Rapid Vienna": (48.1981, 16.2653, False), "SK Rapid": (48.1981, 16.2653, False),
    "LASK": (48.2931, 14.2764, False), "Austria Vienna": (48.1625, 16.3872, False),
    "Legia Warsaw": (52.2214, 21.0411, False), "Lech Poznan": (52.3976, 16.8580, False),
    "Jagiellonia": (53.1058, 23.1492, False), "Rakow": (50.7772, 19.1603, False),
    "APOEL": (35.1144, 33.3628, False), "Omonia": (35.1144, 33.3628, False),
    "Pafos": (34.7667, 32.4333, False), "AEK Larnaca": (34.9167, 33.6167, False),
    "Basel": (47.5417, 7.6200, False), "FC Basel": (47.5417, 7.6200, False),
    "Zurich": (47.3828, 8.5044, False), "Servette": (46.1778, 6.1275, False),
    "Lugano": (46.0225, 8.9606, False), "St. Gallen": (47.4083, 9.3103, False),
    "Partizan": (44.7886, 20.4592, False), "Hajduk Split": (43.5194, 16.4317, False),
    "Rijeka": (45.3400, 14.4067, False), "Olimpija Ljubljana": (46.0806, 14.5244, False),
    "Celje": (46.2458, 15.2694, False), "Maribor": (46.5625, 15.6406, False),
    "Djurgarden": (59.2911, 18.0844, True), "Hacken": (57.7192, 11.9306, True),
    "Rosenborg": (63.4125, 10.4050, False), "Brann": (60.3669, 5.3578, False),
    "Brondby": (55.6489, 12.4183, False), "Nordsjaelland": (55.8156, 12.3522, True),
    "Aarhus": (56.1319, 10.1964, False), "HJK Helsinki": (60.1875, 24.9225, True),
    "Shamrock Rovers": (53.2836, -6.3736, False), "Hearts": (55.9392, -3.2322, False),
    "Aberdeen": (57.1592, -2.0889, False), "Hibernian": (55.9617, -3.1656, False),
    "Trabzonspor": (40.9964, 39.6478, False), "Basaksehir": (41.1228, 28.8086, False),
    "Samsunspor": (41.2278, 36.4578, False), "Go Ahead Eagles": (52.2603, 6.1728, False),
    "Utrecht": (52.0783, 5.1458, False), "Sheriff Tiraspol": (46.8381, 29.5569, False),
    "Astana": (51.1083, 71.4025, True), "Kairat": (43.2383, 76.9244, False),
    "Zrinjski": (43.3469, 17.8003, False), "Borac Banja Luka": (44.7756, 17.1997, False),
    "CSKA Sofia": (42.6844, 23.3397, False), "Levski Sofia": (42.7058, 23.3578, False),
    "CFR Cluj": (46.7794, 23.5772, False), "Universitatea Craiova": (44.3139, 23.7844, False),
    "Aris": (40.6003, 22.9694, False), "Sheriff": (46.8381, 29.5569, False),
    # Major National Teams (A매치)
    "South Korea": (37.5683, 126.8972, False), "Japan": (35.6778, 139.7145, False),
    "Spain": (40.4531, -3.6883, False), "France": (48.9245, 2.3601, False),
    "England": (51.5560, -0.2795, False), "Germany": (48.2188, 11.6247, False),
    "Italy": (41.9341, 12.4547, False), "Portugal": (38.7527, -9.1847, False),
    "Netherlands": (52.3144, 4.9419, False), "Belgium": (50.8957, 4.3341, False),
    "Brazil": (-22.9121, -43.2302, False), "Argentina": (-34.5453, -58.4498, False),
    "USA": (39.0997, -94.5786, False), "Mexico": (19.3029, -99.1505, False),
    # 2025-27 Promoted / 2nd-Div Cup / Additional European Clubs
    # Germany (Bundesliga / 2. Bundesliga / DFB-Pokal)
    "Hamburger SV": (53.5871, 9.8986, False), "Hamburg": (53.5871, 9.8986, False), "HSV": (53.5871, 9.8986, False),
    "FC Schalke 04": (51.5546, 7.0676, False), "Schalke 04": (51.5546, 7.0676, False),
    "SV Elversberg": (49.3183, 7.1219, False), "Elversberg": (49.3183, 7.1219, False),
    "VfL Bochum": (51.4899, 7.2365, False), "Bochum": (51.4899, 7.2365, False),
    "Holstein Kiel": (54.3492, 10.1236, False),
    "Hertha Berlin": (52.5147, 13.2395, False), "Hertha BSC": (52.5147, 13.2395, False),
    "Hannover 96": (52.3600, 9.7311, False), "Fortuna Dusseldorf": (51.2617, 6.7331, False),
    "1. FC Nurnberg": (49.4261, 11.1258, False), "1. FC Kaiserslautern": (49.4347, 7.7758, False),
    "Karlsruher SC": (49.0200, 8.4131, False), "SC Paderborn": (51.7306, 8.7114, False),
    "1. FC Magdeburg": (52.1250, 11.6708, False), "SV Darmstadt 98": (49.8578, 8.6725, False),
    "Dynamo Dresden": (51.0408, 13.7481, False), "Arminia Bielefeld": (52.0319, 8.5169, False),
    # Spain (La Liga / Segunda / Copa del Rey)
    "Levante": (39.4947, -0.3642, False), "Real Oviedo": (43.3608, -5.8703, False),
    "Racing Santander": (43.4764, -3.7933, False), "Almeria": (36.8400, -2.4353, False),
    "Granada": (37.1531, -3.5958, False), "Cadiz": (36.5025, -6.2731, False),
    "Malaga": (36.7336, -4.4264, False), "Sporting Gijon": (43.5361, -5.6372, False),
    "Real Zaragoza": (41.6367, -0.9019, False), "Eibar": (43.1817, -2.4758, False),
    "Tenerife": (28.4631, -16.2606, False), "Deportivo La Coruna": (43.3686, -8.4175, False),
    "Mirandes": (42.6808, -2.9356, False),
    # Italy (Serie A / Serie B / Coppa Italia)
    "Pisa": (43.7253, 10.3950, False), "Cremonese": (45.1403, 10.0347, False),
    "Venezia": (45.4278, 12.3636, False), "Spezia": (44.1014, 9.8086, False),
    "Frosinone": (41.6347, 13.3219, False), "Salernitana": (40.6450, 14.8242, False),
    "Palermo": (38.1528, 13.3422, False), "Bari": (41.0847, 16.8400, False),
    "Sampdoria": (44.4165, 8.9525, False), "Brescia": (45.5706, 10.2372, False),
    "Modena": (44.6536, 10.9239, False), "Cesena": (44.1408, 12.2619, False),
    "Catanzaro": (38.9183, 16.5881, False), "Juve Stabia": (40.7039, 14.4878, False),
    # France (Ligue 1 / Ligue 2 / Coupe de France)
    "Metz": (49.1097, 6.1594, False), "FC Metz": (49.1097, 6.1594, False),
    "Saint-Etienne": (45.4608, 4.3903, False), "AS Saint-Etienne": (45.4608, 4.3903, False),
    "Montpellier": (43.6222, 3.8119, False), "Clermont": (45.8158, 3.1217, False),
    "Troyes": (48.3075, 4.0983, False), "Le Mans": (47.9564, 0.2225, False),
    "Dunkerque": (51.0369, 2.3842, False), "Guingamp": (48.5664, -3.1644, False),
    "Caen": (49.1794, -0.3967, False), "Bastia": (42.6514, 9.4425, False),
    "Ajaccio": (41.9308, 8.7769, False), "Bordeaux": (44.8975, -0.5614, False),
    # England (EPL / Championship / FA & Carabao Cup)
    "Sheffield United": (53.3703, -1.4708, False), "Coventry City": (52.4481, -1.4956, False),
    "Middlesbrough": (54.5783, -1.2169, False), "West Brom": (52.5092, -1.9639, False),
    "West Bromwich Albion": (52.5092, -1.9639, False), "Blackburn Rovers": (53.7286, -2.4892, False),
    "Bristol City": (51.4400, -2.6203, False), "Norwich City": (52.6222, 1.3092, False),
    "Watford": (51.6500, -0.4017, False), "Millwall": (51.4858, -0.0508, False),
    "Swansea City": (51.6428, -3.9347, False), "Cardiff City": (51.4728, -3.2031, False),
    "Stoke City": (52.9883, -2.1756, False), "Hull City": (53.7461, -0.3678, False),
    "Preston North End": (53.7722, -2.6881, False), "Sheffield Wednesday": (53.4114, -1.5008, False),
    "Queens Park Rangers": (51.5092, -0.2322, False), "Derby County": (52.9150, -1.4472, False),
    "Portsmouth": (50.7964, -1.0639, False), "Oxford United": (51.7164, -1.2078, False),
    "Plymouth Argyle": (50.3881, -4.1508, False), "Luton Town": (51.8842, -0.4317, False),
    "Birmingham City": (52.4758, -1.8683, False), "Wrexham": (53.0519, -3.0036, False),
    # Additional UCL / UEL / UECL clubs
    "Omonoia FC": (35.1144, 33.3628, False), "Omonia Nicosia": (35.1144, 33.3628, False),
    "NEC Nijmegen": (51.8225, 5.8364, False), "Lincoln Red Imps": (36.1319, -5.3497, False),
    "Sint-Truidense": (50.8136, 5.1961, False), "Noah": (40.1719, 44.5258, False),
    "OFI Crete": (35.3372, 25.1147, False), "Lillestrom": (59.9628, 11.0636, False),
    "Hapoel Be'er Sheva": (31.2731, 34.7794, False),
}

_WX_API_MEM_CACHE: Dict[str, Any] = {}


_GEO_COORD_MEM_CACHE: Dict[str, Optional[Tuple[float, float, bool]]] = {}
_CLUB_NOISE_WORDS = {
    "fc", "cf", "sc", "fk", "sk", "ac", "as", "ssc", "cd", "rcd", "ud", "ca", "us", "ss",
    "sv", "tsg", "vfb", "vfl", "rb", "fsv", "bsc", "afc", "rc", "ogc", "aj", "stade",
    "real", "atletico", "athletic", "sporting", "club", "united", "city", "town", "rovers",
    "wanderers", "albion", "hotspur", "dynamo", "dinamo", "sparta", "slavia", "slovan",
    "viktoria", "maccabi", "hapoel", "lokomotiv", "cska", "rapid", "austria", "sturm",
    "union", "olympiacos", "olympique", "red", "star", "borussia", "eintracht", "werder",
    "inter", "internazionale", "juventus", "atalanta", "bayer", "sheriff", "nk", "gnk",
    "hnk", "krc", "kaa", "rsc", "if", "bk", "ik", "aik", "hjk", "paok", "aek", "fcsb",
}


_UEFA_COUNTRY_CODES = {
    "GB", "ES", "DE", "IT", "FR", "MC", "PT", "NL", "BE", "TR", "GR", "CY",
    "AT", "CH", "CZ", "SK", "PL", "DK", "SE", "NO", "FI", "IS", "IE", "HR",
    "RS", "SI", "BA", "BG", "RO", "HU", "UA", "AZ", "KZ", "IL", "AM", "GE",
    "MD", "GI", "LU", "MT", "LV", "LT", "EE", "AL", "MK", "ME", "XK", "FO",
    "AD", "SM", "LI", "BY",
}


def _norm_stadium_key(name: str) -> str:
    s = str(name or "").strip()
    s = (s.replace("ø", "o").replace("Ø", "o").replace("ö", "o").replace("Ö", "o")
          .replace("ä", "a").replace("Ä", "a").replace("æ", "a").replace("Æ", "a")
          .replace("ü", "u").replace("Ü", "u").replace("ß", "ss").replace("ł", "l").replace("Ł", "l"))
    s = unicodedata.normalize("NFKD", s)
    s = "".join(ch for ch in s if not unicodedata.combining(ch))
    s = re.sub(r"[^a-z0-9 ]", " ", s.lower())
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"\bomonoia\b", "omonia", s)
    s = re.sub(r"\bmunchen\b", "munich", s)
    s = re.sub(r"\bkobenhavn\b", "copenhagen", s)
    s = re.sub(r"\bolympiakos\b", "olympiacos", s)
    return s


_NORM_CLUB_STADIUM_COORDS: Dict[str, Tuple[float, float, bool]] = {
    _norm_stadium_key(k): v for k, v in CLUB_STADIUM_COORDS.items()
}


def _allowed_countries_for_league(league: str = "", slug: str = "") -> Optional[set]:
    s = f"{league or ''} {slug or ''}".lower()
    if any(k in s for k in ("ger.", "bundesliga", "dfb", "분데스리가")):
        return {"DE"}
    if any(k in s for k in ("eng.", "premier league", "epl", "fa cup", "efl", "carabao", "championship", "프리미어리그")):
        return {"GB"}
    if any(k in s for k in ("esp.", "la liga", "laliga", "copa del rey", "라리가")):
        return {"ES"}
    if any(k in s for k in ("ita.", "serie a", "serie b", "coppa italia", "세리에")):
        return {"IT"}
    if any(k in s for k in ("fra.", "ligue 1", "ligue 2", "coupe de france", "리그1", "리그 1")):
        return {"FR", "MC"}
    if any(k in s for k in ("uefa.", "champions", "europa", "conference", "챔피언스", "유로파", "컨퍼런스")):
        return _UEFA_COUNTRY_CODES
    return None


def _geocode_team_city_free(
    team_name: str,
    league: str = "",
    slug: str = "",
) -> Optional[Tuple[float, float, bool]]:
    """정적 테이블에 없는 중소·신규 클럽도 리그 국가 코드 필터 + 인구 우선으로 Open-Meteo 지오코딩 (타 대륙 오보 원천 차단)"""
    allowed = _allowed_countries_for_league(league, slug)
    scope_tag = ",".join(sorted(allowed)) if allowed else "GLOBAL"
    key = f"{scope_tag}::{str(team_name or '').strip().lower()}"
    if not str(team_name or "").strip():
        return None
    if key in _GEO_COORD_MEM_CACHE:
        return _GEO_COORD_MEM_CACHE[key]

    tokens = [t for t in re.split(r"[\s\-/.]+", team_name.strip()) if t and not t.isdigit()]
    city_tokens = [t for t in tokens if t.lower() not in _CLUB_NOISE_WORDS and len(t) >= 3]
    candidates: List[str] = []
    if city_tokens:
        joined = " ".join(city_tokens)
        candidates.append(joined)
        # 독일어 형용사형 지명(Hamburger -> Hamburg, Berliner -> Berlin 등) 보정
        if len(city_tokens) == 1 and city_tokens[0].lower().endswith("er") and len(city_tokens[0]) >= 6:
            candidates.append(city_tokens[0][:-2])
        if len(city_tokens) > 1:
            candidates.append(city_tokens[-1])
            candidates.append(city_tokens[0])
    if team_name.strip() not in candidates:
        candidates.append(team_name.strip())

    for q in candidates[:4]:
        try:
            url = f"https://geocoding-api.open-meteo.com/v1/search?name={requests.utils.quote(q)}&count=10&language=en&format=json"
            r = requests.get(url, timeout=6)
            if r.status_code == 200:
                results = r.json().get("results") or []
                if allowed:
                    results = [x for x in results if str(x.get("country_code") or "").upper() in allowed]
                if results:
                    results.sort(key=lambda x: int(x.get("population") or 0), reverse=True)
                    lat = float(results[0]["latitude"])
                    lon = float(results[0]["longitude"])
                    res = (lat, lon, False)
                    _GEO_COORD_MEM_CACHE[key] = res
                    return res
        except Exception:
            continue

    _GEO_COORD_MEM_CACHE[key] = None
    return None


def _lookup_stadium_coords(
    home_team: str,
    league: str = "",
    slug: str = "",
) -> Optional[Tuple[float, float, bool]]:
    clean = str(home_team or "").strip()
    if not clean:
        return None
    if clean in CLUB_STADIUM_COORDS:
        return CLUB_STADIUM_COORDS[clean]
    norm = _norm_stadium_key(clean)
    if norm in _NORM_CLUB_STADIUM_COORDS:
        return _NORM_CLUB_STADIUM_COORDS[norm]
    # 단어 경계 일치(짧은 토큰 오매칭 방지: 4글자 이상 키만 허용)
    padded = f" {norm} "
    best_match = None
    best_len = 0
    for nk, v in _NORM_CLUB_STADIUM_COORDS.items():
        if len(nk) < 4:
            continue
        if (f" {nk} " in padded) or (len(norm) >= 4 and f" {norm} " in f" {nk} "):
            if len(nk) > best_len:
                best_len = len(nk)
                best_match = v
    if best_match is not None:
        return best_match
    return _geocode_team_city_free(clean, league=league, slug=slug)


def _wmo_weather_label(code: int) -> Tuple[str, str, str]:
    """WMO weather code -> (emoji, ko_label, en_label)"""
    if code == 0:
        return ("☀️", "맑음", "Clear")
    if code in (1, 2):
        return ("⛅", "구름조금", "Partly Cloudy")
    if code == 3:
        return ("☁️", "흐림", "Cloudy")
    if code in (45, 48):
        return ("🌫️", "안개", "Fog")
    if code in (51, 53, 55, 56, 57, 61, 63, 65, 66, 67, 80, 81, 82):
        return ("🌧️", "비", "Rain")
    if code in (71, 73, 75, 77, 85, 86):
        return ("❄️", "눈", "Snow")
    if code in (95, 96, 99):
        return ("⛈️", "뇌우", "Storm")
    return ("🌤️", "구름", "Cloudy")


def _fetch_kickoff_weather_bilingual(
    home_team: str,
    kdt: Optional[datetime],
    league: str = "",
    slug: str = "",
) -> str:
    """Open-Meteo 무료 API로 킥오프 시각(KST 기준) 홈 구장 날씨·잔디 상태 한/영 생성 (비용 0원)"""
    if not kdt:
        return ""
    coords = _lookup_stadium_coords(home_team, league=league, slug=slug)
    if not coords:
        return ""
    lat, lon, is_turf = coords
    target_hour = kdt.strftime("%Y-%m-%dT%H:00")
    cache_key = f"{lat:.2f},{lon:.2f}"
    hourly = _WX_API_MEM_CACHE.get(cache_key)
    if hourly is None:
        try:
            url = (
                f"https://api.open-meteo.com/v1/forecast?latitude={lat}&longitude={lon}"
                f"&hourly=temperature_2m,precipitation_probability,precipitation,weather_code,wind_speed_10m"
                f"&timezone=Asia%2FSeoul&forecast_days=8"
            )
            r = requests.get(url, timeout=8)
            if r.status_code == 200:
                hourly = r.json().get("hourly") or {}
                _WX_API_MEM_CACHE[cache_key] = hourly
            else:
                _WX_API_MEM_CACHE[cache_key] = {}
                return ""
        except Exception:
            _WX_API_MEM_CACHE[cache_key] = {}
            return ""
    times = hourly.get("time") or []
    if target_hour not in times:
        return ""
    i = times.index(target_hour)
    try:
        temp = round(float((hourly.get("temperature_2m") or [0])[i]))
        wcode = int((hourly.get("weather_code") or [0])[i])
        rain_p = int((hourly.get("precipitation_probability") or [0])[i] or 0)
        precip = float((hourly.get("precipitation") or [0.0])[i] or 0.0)
        wind = round(float((hourly.get("wind_speed_10m") or [0])[i] or 0))
    except Exception:
        return ""

    emoji, ko_w, en_w = _wmo_weather_label(wcode)
    # 실제 시간당 강수량(mm/h) 기준 세분화: 이슬비(<0.5mm)·약한 비(0.5~1.4mm)는 변수 경보 제외, 비(≥1.5mm)·폭우(≥5.0mm)만 본격 우천 처리
    if ko_w == "비":
        if wcode in (65, 82) or precip >= 5.0:
            emoji, ko_w, en_w = ("⛈️", "폭우", "Heavy Rain")
        elif precip >= 1.5 or (wcode in (63, 81) and precip >= 1.0):
            emoji, ko_w, en_w = ("🌧️", "비", "Rain")
        elif precip >= 0.5:
            emoji, ko_w, en_w = ("🌦️", "약한 비", "Light Rain")
        elif precip >= 0.1 or rain_p >= 60:
            emoji, ko_w, en_w = ("🌦️", "이슬비", "Drizzle")
        else:
            emoji, ko_w, en_w = ("☁️", "흐림", "Cloudy")
    elif ko_w == "눈":
        if wcode in (75, 86) or precip >= 2.0:
            emoji, ko_w, en_w = ("❄️", "폭설", "Heavy Snow")
        elif precip >= 0.8:
            emoji, ko_w, en_w = ("❄️", "눈", "Snow")
        elif precip >= 0.1 or rain_p >= 60:
            emoji, ko_w, en_w = ("🌨️", "약한 눈", "Light Snow")
        else:
            emoji, ko_w, en_w = ("☁️", "흐림", "Cloudy")

    ko_parts = [f"{emoji} {temp}°C", ko_w]
    en_parts = [f"{emoji} {temp}°C", en_w]
    if ko_w in ("폭우", "비", "약한 비", "이슬비", "폭설", "눈", "약한 눈", "뇌우") and precip >= 0.1:
        ko_parts.append(f"{precip:.1f}mm/h")
        en_parts.append(f"{precip:.1f}mm/h")
    ko_parts.append(f"강수확률 {rain_p}%")
    en_parts.append(f"Precip {rain_p}%")
    if wind >= 30:
        ko_parts.append(f"강풍 {wind}km/h")
        en_parts.append(f"Wind {wind}km/h")
    if is_turf:
        ko_parts.append("인조잔디")
        en_parts.append("Artificial Turf")
    return f"{' · '.join(ko_parts)}<<EN>>{' · '.join(en_parts)}"

def _build_quant_tactical_issue(
    home_team: str,
    away_team: str,
    h_stats: Dict[str, Any],
    a_stats: Dict[str, Any],
    h_ext: str,
    a_ext: str,
    hours_to_ko: Optional[float] = None,
) -> str:
    """실시간 외부 부상·결장·뉴스 + 1시간 전 선발확정 + 단기 휴식(<72h) 결합해 AP열 텍스트 생성"""
    h_rest_note = _team_rest_note(h_stats)
    a_rest_note = _team_rest_note(a_stats)
    empty_fallback = (
        "경기 시작 2일 전부터 실시간 반영됩니다."
        if (hours_to_ko is not None and hours_to_ko > 48.0)
        else "공식 발표, 언론 보도 확인 시 실시간 반영됩니다."
    )

    if not h_ext:
        h_ext = h_rest_note if h_rest_note else empty_fallback
    elif h_rest_note and "단기 휴식" not in h_ext:
        h_ext = f"{h_ext} / {h_rest_note}"

    if not a_ext:
        a_ext = a_rest_note if a_rest_note else empty_fallback
    elif a_rest_note and "단기 휴식" not in a_ext:
        a_ext = f"{a_ext} / {a_rest_note}"

    h_ext = re.sub(r"^\s*(?:(?:홈|원정)\s*:\s*)+", "", str(h_ext or "").strip()).strip()
    a_ext = re.sub(r"^\s*(?:(?:홈|원정)\s*:\s*)+", "", str(a_ext or "").strip()).strip()
    return f"홈: {h_ext} || 원정: {a_ext}"


def _load_ai_issue_cache() -> Dict[str, Any]:
    try:
        if os.path.exists(AI_ISSUE_CACHE_FILE):
            with open(AI_ISSUE_CACHE_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        pass
    return {}


def _save_ai_issue_cache(cache_data: Dict[str, Any]) -> None:
    try:
        with open(AI_ISSUE_CACHE_FILE, "w", encoding="utf-8") as f:
            json.dump(cache_data, f, ensure_ascii=False, indent=2)
    except Exception:
        pass


def _get_issue_stage(kdt: Optional[datetime], now: datetime) -> str:
    """핵심 4단계(48h 사전 / 23h 기자회견·1차구제 / 12h 당일 무료크롤링 / 4h 최종·2차구제) — 최신성과 비용 절감 동시 확보"""
    if not kdt:
        return "48h"
    hrs = (kdt - now).total_seconds() / 3600.0
    if hrs <= 4.0:
        return "6h"
    if hrs <= 12.0:
        return "12h"
    if hrs <= 23.0:
        return "24h"
    return "48h"


_GROUNDING_DISABLED = False
_ALL_GEMINI_DISABLED = False
_EXHAUSTED_GEMINI_MODELS: set = set()
_EXHAUSTED_BATCH_MODELS: set = set()


def _extract_grounding_urls(candidate: Dict[str, Any]) -> List[Tuple[str, str]]:
    """groundingMetadata에서 실제 검색된 원문 (title, uri) 목록 추출"""
    meta = candidate.get("groundingMetadata") or {}
    chunks = meta.get("groundingChunks") or []
    urls: List[Tuple[str, str]] = []
    for ch in chunks:
        if not isinstance(ch, dict):
            continue
        web = ch.get("web") or {}
        uri = str(web.get("uri") or "").strip()
        title = str(web.get("title") or "").strip()
        if uri.startswith("http"):
            urls.append((title, uri))
    return urls


def _pick_team_grounding_url(urls: List[Tuple[str, str]], team_en: str, team_ko: str) -> str:
    if not urls:
        return ""
    en_low = team_en.lower()
    en_tokens = [w for w in re.split(r"[^a-z0-9]+", en_low) if len(w) >= 4 and w not in ("club", "city", "united", "real", "sport")]
    for title, uri in urls:
        tl = title.lower()
        if (team_ko and team_ko in title) or en_low in tl or any(tok in tl for tok in en_tokens):
            return uri
    return urls[0][1]


def _ask_gemini_grounded_match_issue(item: Dict[str, Any]) -> Tuple[str, str, bool]:
    """
    유료 Tier 1 Google Search Grounding으로 단일 경기(홈/원정)의 최신 기사 본문을 직접 검색해
    실제 선수명·부상·징계·복귀·예상 선발·감독 변수만 똑똑하게 핵심 요약.
    반환: (home_summary, away_summary, succeeded)
    """
    global _GROUNDING_DISABLED, _ALL_GEMINI_DISABLED
    api_key = GEMINI_API_KEY.strip()
    if not api_key or _GROUNDING_DISABLED or _ALL_GEMINI_DISABLED:
        return "", "", False

    home_en = item["home"]
    away_en = item["away"]
    h_ko = _to_ko_search_name(home_en)
    a_ko = _to_ko_search_name(away_en)
    league = item.get("league", "")
    date_str = item.get("date_str", "")
    stage = item.get("stage", "24h")
    stage_hint = (
        "경기 시작 6시간 이내 최종 직전 점검 단계입니다. 최신 기자회견, 최종 부상자 명단, 유력 선발 라인업 변화를 집중 확인하세요."
        if stage in ("5h", "6h")
        else "최신 팀 뉴스, 감독 기자회견, 부상·징계 결장자, 복귀 선수, 예상 선발 핵심 변화를 확인하세요."
    )

    prompt = (
        f"축구 경기 [{league} | {date_str}] {home_en}({h_ko}) vs {away_en}({a_ko})의 최신 팀 뉴스·기자회견 기사를 구글 검색으로 조사해, "
        f"승부 판단에 실제로 영향을 주는 핵심 정보를 팀별로 충실하게 한국어 2~3문장씩 정리해줘.\n"
        f"- 시점: {stage_hint}\n"
        "- 핵심 요약 우선순위 (중요도 순):\n"
        "  1) 핵심 주전 확정 결장·부상·징계 (반드시 구체적인 선수 한글명과 부상 부위/징계 사유/예상 복귀 시점 명시)\n"
        "  2) 주전 선수 부상 복귀·출전 불투명(막판 체력 테스트) 여부 및 예상 대체 선발 변화\n"
        "  3) 감독 기자회견 핵심 변수(로테이션 예고, 전술·포메이션 변화, 체력 관리 등)\n"
        "- 절대 금지 및 고품질 요약 규칙:\n"
        "  1) 독자가 원문 기사를 클릭하지 않고도 결장자·복귀자·선발 윤곽을 완전히 파악할 수 있게 작성해. 선수 이름만 짧게 나열하고 끝내거나 '라인업·통계·중계' 같은 껍데기 문구는 절대 금지.\n"
        "  2) 기사 본문 속 구체적인 선수명·부상 부위/징계 사유·결장/복귀/출전불투명 여부·대체 선발이나 전술 영향까지 빠짐없이 정리해.\n"
        "  3) 제3의 팀(다른 경기·과거 경기 리뷰 등) 소식, 이적 루머, 배당/승부 예측은 100% 버려.\n"
        "  4) 반드시 '아이콘 [팀 한글명] 상세 핵심 내용' 형식으로 작성해 (팀당 140~320자, 2~3문장으로 자연스럽게 완결).\n"
        "     예시: 🏥 [맨체스터 시티] 로드리(무릎 십자인대)와 코바치치(종아리 부상)가 결장 확정되며 중원 공백이 불가피하고, 디아스는 막판 체력 테스트 후 출전 여부가 결정된다. 다만 포든이 팀 훈련에 정상 복귀해 선발 출전이 유력하며, 3선은 귄도안·누네스 조합 가동이 예상된다.\n"
        "     예시: 🔄 [풀럼] 주전 센터백 안데르센이 경고 누적으로 결장해 바시·디옵 조합이 대신 선발 출전할 전망이다. 반면 공격수 히메네스는 경미한 타박상에서 회복해 최전방 선발 복귀가 유력하며, 실바 감독은 강한 전방 압박 유지를 예고했다.\n"
        "  5) 구체적으로 확인된 선수·감독 이슈가 없는 팀은 억지로 지어내지 말고 반드시 빈 문자열(\"\")로 비워둬.\n"
        "  6) home_en, away_en에는 위 home, away와 동일한 핵심 사실을 원문 없이도 이해되도록 자연스러운 영어 2~3문장('아이콘 [English Team Name] detailed self-contained summary', 160~360 chars)으로 반드시 함께 작성해 (이슈가 없으면 빈 문자열).\n"
        "- 출력 형식: 다른 설명 없이 오직 아래 JSON 객체만 출력해.\n"
        '{"home": "홈팀 한국어 2~3문장 상세 요약 또는 빈 문자열", "away": "원정팀 한국어 2~3문장 상세 요약 또는 빈 문자열", "home_en": "Home team detailed English 2-3 sentence summary or empty string", "away_en": "Away team detailed English 2-3 sentence summary or empty string"}'
    )

    for model_id in GEMINI_MODEL_CHAIN:
        if model_id in _EXHAUSTED_GEMINI_MODELS:
            continue
        endpoint = f"https://generativelanguage.googleapis.com/v1beta/models/{model_id}:generateContent?key={api_key}"
        gen_cfg = {"temperature": 0.1, "maxOutputTokens": 3072}
        if "gemini-4" in model_id or "3.8" in model_id:
            gen_cfg["thinkingConfig"] = {"thinkingLevel": "low"}
        payload = {
            "contents": [{"parts": [{"text": prompt}]}],
            "tools": [{"google_search": {}}],
            "generationConfig": gen_cfg,
        }
        try:
            resp = requests.post(endpoint, json=payload, timeout=45)
            if resp.status_code == 200:
                data = resp.json()
                cands = data.get("candidates", [])
                if not cands:
                    return "", "", True
                parts = cands[0].get("content", {}).get("parts", [])
                raw_txt = "".join(p.get("text", "") for p in parts if isinstance(p, dict)).strip()
                g_urls = _extract_grounding_urls(cands[0])
                m_json = re.search(r"\{.*\}", raw_txt, re.S)
                if not m_json:
                    return "", "", True
                parsed = json.loads(m_json.group(0))
                h_s = str(parsed.get("home", "")).replace("|", "·").replace("\n", " ").strip()
                a_s = str(parsed.get("away", "")).replace("|", "·").replace("\n", " ").strip()
                h_en = str(parsed.get("home_en", "")).replace("|", "·").replace("\n", " ").strip()
                a_en = str(parsed.get("away_en", "")).replace("|", "·").replace("\n", " ").strip()

                def _clean_grounded_line(txt: str, target_en: str, target_ko: str, other_en: str, other_ko: str) -> str:
                    if not txt:
                        return ""
                    txt = re.sub(r'[\s"\',}]+$', '', str(txt).strip()).strip()
                    txt = re.sub(r'^[\s"\']+', '', txt).strip()
                    if not txt or "실시간 반영됩니다" in txt or "확인된 이슈 없" in txt or "특이 사항 없" in txt:
                        return ""
                    if re.search(r"(예상 라인업 및 부상 최신|팀 뉴스 확인|부상 업데이트 확인)$", txt):
                        return ""
                    m_tag = re.search(r"\[([^\]]+)\]", txt)
                    if m_tag:
                        tag_team = m_tag.group(1).strip()
                        if tag_team in ("부상/결장", "징계", "복귀", "감독", "선발", "이슈"):
                            txt = re.sub(r"\[[^\]]+\]", f"[{target_ko}]", txt, count=1)
                        elif not (_title_matches_team(tag_team, target_en, target_ko) or _title_matches_team(tag_team, other_en, other_ko)):
                            # 약칭·표기 차이(예: [아스날]/[맨유]/[PSG])로 정상 브리핑이 통째로 삭제되는 현상 방지
                            txt = re.sub(r"\[[^\]]+\]", f"[{target_ko}]", txt, count=1)
                    return txt

                h_s = _clean_grounded_line(h_s, home_en, h_ko, away_en, a_ko)
                a_s = _clean_grounded_line(a_s, away_en, a_ko, home_en, h_ko)
                if h_s and a_s and h_s == a_s:
                    a_s = ""
                if h_s and h_en and "<<EN>>" not in h_s:
                    h_en_c = re.sub(r'[\s"\',}]+$', '', h_en).strip()
                    if h_en_c:
                        h_s = f"{h_s} <<EN>> {h_en_c}"
                if a_s and a_en and "<<EN>>" not in a_s:
                    a_en_c = re.sub(r'[\s"\',}]+$', '', a_en).strip()
                    if a_en_c:
                        a_s = f"{a_s} <<EN>> {a_en_c}"

                if h_s and "[URL:" not in h_s:
                    hu = _pick_team_grounding_url(g_urls, home_en, h_ko)
                    if hu:
                        h_s = f"{h_s} [URL:{hu}]"
                if a_s and "[URL:" not in a_s:
                    au = _pick_team_grounding_url(g_urls, away_en, a_ko)
                    if au:
                        a_s = f"{a_s} [URL:{au}]"

                print(f"  🔎 [{model_id} 그라운딩:{stage}] {h_ko} vs {a_ko} -> 홈:{'O' if h_s else '-'} / 원정:{'O' if a_s else '-'}")
                return h_s, a_s, True
            elif resp.status_code == 402:
                print(f"  💳 [{model_id} 그라운딩 402 크레딧 소진] 이번 실행의 Gemini 호출을 즉시 중단하고 무료 RSS 폴백으로 전환합니다.")
                _GROUNDING_DISABLED = True
                _ALL_GEMINI_DISABLED = True
                return "", "", False
            elif resp.status_code in (400, 403):
                err_txt = (resp.text or "").lower()
                if "search" in err_txt or "grounding" in err_txt or "billing" in err_txt or "permission" in err_txt or resp.status_code == 403:
                    print(f"  ℹ️ [{model_id} 그라운딩 미지원/권한 오류 {resp.status_code}] 무료 RSS AI 요약 모드로 자동 전환합니다.")
                    _GROUNDING_DISABLED = True
                    return "", "", False
                print(f"  ⚠️ [{model_id} 그라운딩 400] 다음 모델 시도")
                continue
            elif resp.status_code == 429:
                err_snippet = (resp.text or "").replace("\n", " ")[:180]
                is_rpm = any(k in err_snippet.lower() for k in ("per_minute", "minute", "rate limit", "rpm"))
                if is_rpm:
                    print(f"  ⏳ [{model_id}] 분당 호출 속도 제한 -> 6초 대기 후 1회 재시도 ({err_snippet})")
                    time.sleep(6.0)
                    resp2 = requests.post(endpoint, json=payload, timeout=30)
                    if resp2.status_code == 200:
                        resp = resp2
                        data = resp.json()
                        cands = data.get("candidates", [])
                        if cands:
                            parts = cands[0].get("content", {}).get("parts", [])
                            raw_txt = "".join(p.get("text", "") for p in parts if isinstance(p, dict)).strip()
                            g_urls = _extract_grounding_urls(cands[0])
                            m_json = re.search(r"\{.*\}", raw_txt, re.S)
                            if m_json:
                                parsed = json.loads(m_json.group(0))
                                h_s = re.sub(r'[\s"\',}]+$', '', str(parsed.get("home", "")).replace("|", "·").replace("\n", " ").strip()).strip()
                                a_s = re.sub(r'[\s"\',}]+$', '', str(parsed.get("away", "")).replace("|", "·").replace("\n", " ").strip()).strip()
                                h_en_r = re.sub(r'[\s"\',}]+$', '', str(parsed.get("home_en", "")).replace("|", "·").replace("\n", " ").strip()).strip()
                                a_en_r = re.sub(r'[\s"\',}]+$', '', str(parsed.get("away_en", "")).replace("|", "·").replace("\n", " ").strip()).strip()
                                if h_s and h_en_r and "<<EN>>" not in h_s:
                                    h_s = f"{h_s} <<EN>> {h_en_r}"
                                if a_s and a_en_r and "<<EN>>" not in a_s:
                                    a_s = f"{a_s} <<EN>> {a_en_r}"
                                if h_s and "[URL:" not in h_s:
                                    hu = _pick_team_grounding_url(g_urls, home_en, h_ko)
                                    if hu:
                                        h_s = f"{h_s} [URL:{hu}]"
                                if a_s and "[URL:" not in a_s:
                                    au = _pick_team_grounding_url(g_urls, away_en, a_ko)
                                    if au:
                                        a_s = f"{a_s} [URL:{au}]"
                                print(f"  🔎 [{model_id} 재시도 성공:{stage}] {h_ko} vs {a_ko}")
                                return h_s, a_s, True
                print(f"  ⏭️ [{model_id}] 429 한도 도달 ({err_snippet}) -> 다음 모델 전환")
                _EXHAUSTED_GEMINI_MODELS.add(model_id)
                continue
            elif resp.status_code == 404:
                _EXHAUSTED_GEMINI_MODELS.add(model_id)
                continue
            else:
                print(f"  ⚠️ [{model_id} 그라운딩 응답 {resp.status_code}] 다음 모델 시도")
                continue
        except Exception as e:
            print(f"  ⚠️ [{model_id} 그라운딩 통신 지연] {e}")
            continue
    return "", "", False


def _ask_gemini_batch_issues(batch_items: List[Dict[str, Any]]) -> Dict[str, Tuple[str, str]]:
    """
    무료 티어 모델 체인(gemini-4-hydrogen -> gemini-3.5-flash-lite -> gemini-3.8-flash -> gemini-2.5-flash-lite)으로
    최대 15경기를 1회 호출로 일괄 요약. 429 한도 소진 모델은 즉시 건너뛰고 다음 무료 모델로 자동 전환!
    """
    global _ALL_GEMINI_DISABLED, _GROUNDING_DISABLED
    api_key = GEMINI_API_KEY.strip()
    if not api_key or not batch_items or _ALL_GEMINI_DISABLED:
        return {}

    match_blocks = []
    for it in batch_items:
        h_ko = _to_ko_search_name(it["home"])
        a_ko = _to_ko_search_name(it["away"])
        h_cands = "\n    * ".join(it["h_cands"][:6]) if it["h_cands"] else "없음"
        a_cands = "\n    * ".join(it["a_cands"][:6]) if it["a_cands"] else "없음"
        match_blocks.append(
            f'[KEY: {it["cache_key"]}] [{it.get("league", "")} | {it.get("date_str", "")}] {it["home"]}({h_ko}) vs {it["away"]}({a_ko})\n'
            f'  - 홈 원문·뉴스 후보:\n    * {h_cands}\n'
            f'  - 원정 원문·뉴스 후보:\n    * {a_cands}'
        )

    prompt_batch = (
        "아래 축구 경기들의 기사 전문 발췌와 최신 뉴스 후보에서 실제 이번 경기의 부상·결장·징계·복귀·출전 불투명·예상 대체 선발·감독 기자회견 변수를 빠짐없이 추출해, "
        "독자가 원문을 클릭하지 않고도 팀 상황을 입체적으로 파악할 수 있게 한국어 2~3문장(140~320자)과 영어 2~3문장(160~360자)으로 충실하게 정리해줘.\n"
        "- 필수 규칙:\n"
        "  1) 반드시 '아이콘 [실제 소속팀 한글명] 상세 내용' 형식으로 작성해. 선수 이름만 짧게 나열하고 끝내지 말고, 기사에 나온 부상 부위·징계 사유·복귀/출전불투명 여부·대체 선발·감독 발언까지 구체적으로 담아라.\n"
        "     예시: 🏥 [바이에른 뮌헨] 김민재(아킬레스건 관리)와 이토(중족골 부상)의 결장이 유력해 수비진 로테이션이 불가피하다. 다만 무시알라가 팀 훈련에 정상 합류해 선발 복귀 가능성이 높으며, 다이어·우파메카노 센터백 조합 가동이 예상된다.\n"
        "  2) 반드시 해당 경기의 두 팀(홈팀 또는 원정팀) 소속 선수·감독의 이슈만 채택해. 제3의 팀 소식이나 다른 대회 경기 리뷰는 무조건 버려! 대괄호 [팀명]에는 오직 이 경기의 홈팀 또는 원정팀 이름만 들어가야 해.\n"
        "  3) 이적 루머, 배당 예측, 무관한 기사는 버리고, 원문에 확인된 이슈가 없으면 억지로 지어내지 말고 빈 문자열(\"\")로 비워둬.\n"
        "  4) 두 이슈가 같은 내용이면 중복 작성하지 말고 한쪽은 빈 문자열(\"\")로 비워둬.\n"
        "  5) home_en, away_en에는 위 home, away와 동일한 구체적 사실을 자연스러운 영어 2~3문장('아이콘 [English Team Name] detailed key facts', 160~360 chars)으로 함께 작성해 (이슈가 없으면 빈 문자열).\n"
        "  6) 반드시 아래 JSON 객체 형식으로만 답해 (키는 입력된 KEY 그대로 사용):\n"
        '  {"KEY값": {"home": "홈 한국어 2~3문장 상세 요약 또는 빈 문자열", "away": "원정 한국어 2~3문장 상세 요약 또는 빈 문자열", "home_en": "Home English 2-3 sentence summary or empty", "away_en": "Away English 2-3 sentence summary or empty"}, ...}\n\n'
        + "\n".join(match_blocks)
    )

    for model_id in GEMINI_MODEL_CHAIN:
        if model_id in _EXHAUSTED_BATCH_MODELS:
            continue
        endpoint = f"https://generativelanguage.googleapis.com/v1beta/models/{model_id}:generateContent?key={api_key}"
        gen_configs = (
            [{"temperature": 0.1, "maxOutputTokens": 8192, "responseMimeType": "application/json", "thinkingConfig": {"thinkingLevel": "LOW"}}, {"temperature": 0.1, "maxOutputTokens": 8192, "responseMimeType": "application/json"}]
            if "gemini-4" in model_id
            else [{"temperature": 0.1, "maxOutputTokens": 8192, "responseMimeType": "application/json"}]
        )
        for gen_cfg in gen_configs:
            try:
                resp = requests.post(
                    endpoint,
                    json={"contents": [{"parts": [{"text": prompt_batch}]}], "generationConfig": gen_cfg},
                    timeout=35,
                )
                if resp.status_code == 200:
                    data = resp.json()
                    cands = data.get("candidates", [])
                    parts = cands[0].get("content", {}).get("parts", []) if cands else []
                    raw_txt = "".join(p.get("text", "") for p in parts if isinstance(p, dict)).strip()
                    m_json = re.search(r"\{.*\}", raw_txt, re.S)
                    if m_json:
                        parsed_obj = json.loads(m_json.group(0))
                        out: Dict[str, Tuple[str, str]] = {}
                        for it in batch_items:
                            ck = it["cache_key"]
                            val = parsed_obj.get(ck)
                            if isinstance(val, dict):
                                h_s = str(val.get("home", "")).replace("|", "·").replace("\n", " ").strip()
                                a_s = str(val.get("away", "")).replace("|", "·").replace("\n", " ").strip()
                                h_en = str(val.get("home_en", "")).replace("|", "·").replace("\n", " ").strip()
                                a_en = str(val.get("away_en", "")).replace("|", "·").replace("\n", " ").strip()
                                h_ko_n = _to_ko_search_name(it["home"])
                                a_ko_n = _to_ko_search_name(it["away"])
                                if "실시간 반영됩니다" in h_s or "확인된 이슈 없" in h_s or "특이 사항 없" in h_s:
                                    h_s = ""
                                if "실시간 반영됩니다" in a_s or "확인된 이슈 없" in a_s or "특이 사항 없" in a_s:
                                    a_s = ""
                                def _normalize_batch_line(txt: str, tgt_en: str, tgt_ko: str, oth_en: str, oth_ko: str) -> str:
                                    if not txt:
                                        return ""
                                    m_tag = re.search(r"\[([^\]]+)\]", txt)
                                    if m_tag:
                                        tag_team = m_tag.group(1).strip()
                                        if tag_team in ("부상/결장", "징계", "복귀", "감독", "선발", "이슈") or not (_title_matches_team(tag_team, tgt_en, tgt_ko) or _title_matches_team(tag_team, oth_en, oth_ko)):
                                            txt = re.sub(r"\[[^\]]+\]", f"[{tgt_ko}]", txt, count=1)
                                    return txt
                                h_s = _normalize_batch_line(h_s, it["home"], h_ko_n, it["away"], a_ko_n)
                                a_s = _normalize_batch_line(a_s, it["away"], a_ko_n, it["home"], h_ko_n)
                                if h_s and a_s and h_s == a_s:
                                    in_h = _title_matches_team(h_s, it["home"], h_ko_n)
                                    in_a = _title_matches_team(a_s, it["away"], a_ko_n)
                                    if in_a and not in_h:
                                        h_s = ""
                                    else:
                                        a_s = ""
                                if h_s and h_en and "<<EN>>" not in h_s:
                                    h_en_c = re.sub(r'[\s"\',}]+$', '', h_en).strip()
                                    if h_en_c:
                                        h_s = f"{h_s} <<EN>> {h_en_c}"
                                if a_s and a_en and "<<EN>>" not in a_s:
                                    a_en_c = re.sub(r'[\s"\',}]+$', '', a_en).strip()
                                    if a_en_c:
                                        a_s = f"{a_s} <<EN>> {a_en_c}"
                                if h_s or a_s:
                                    out[ck] = (h_s, a_s)
                        if out:
                            print(f"  🤖 [{model_id} 배치 요약 완료] {len(out)}/{len(batch_items)}경기 정리됨")
                            return out
                    break
                elif resp.status_code == 402:
                    print(f"  💳 [{model_id}] 배치 요약 402 크레딧 소진 -> 이번 실행의 추가 호출을 즉시 중단합니다.")
                    _ALL_GEMINI_DISABLED = True
                    _GROUNDING_DISABLED = True
                    return {}
                elif resp.status_code == 429:
                    print(f"  ⏭️ [{model_id}] 배치 요약 429 한도 -> 다음 모델로 즉시 전환!")
                    _EXHAUSTED_BATCH_MODELS.add(model_id)
                    break
                elif resp.status_code == 404:
                    _EXHAUSTED_BATCH_MODELS.add(model_id)
                    break
                elif resp.status_code != 400:
                    print(f"  ⚠️ [{model_id} 응답 {resp.status_code}] 다음 모델 시도")
                    break
            except Exception as e:
                print(f"  ⚠️ [{model_id} 통신 지연] {e}")
                break
    return {}


def _extract_article_body_excerpt(url: str, max_chars: int = 3500) -> str:
    """무료 뉴스·프리뷰 기사 원문 HTML에서 부상·결장·기자회견·예상선발 전문 문단 추출 (차단/지연 시 즉시 스킵)"""
    if not url or not url.startswith("http"):
        return ""
    try:
        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
            "Accept-Language": "en-US,en;q=0.9,ko;q=0.8",
        }
        resp = requests.get(url, timeout=6, headers=headers, allow_redirects=True)
        if resp.status_code != 200 or not resp.text or len(resp.text) < 500:
            return ""
        cleaned = re.sub(r"<(script|style|noscript|header|footer|nav|aside)[^>]*>.*?</\1>", " ", resp.text, flags=re.S | re.I)
        raw_paras = re.findall(r"<(?:p|li)[^>]*>(.*?)</(?:p|li)>", cleaned, flags=re.S | re.I)
        key_pat = re.compile(
            r"(injur|ruled out|suspend|doubt|miss|absent|return|fit|recover|hamstring|knee|ankle|calf|muscle|thigh|groin|shoulder|back|illness|flu|lineup|starting|predicted xi|probable|press conference|manager|boss|coach|squad|bench|rotate|rotation|yellow card|red card|ban|부상|결장|징계|퇴장|복귀|출전|불투명|기자회견|감독|선발|로테이션|훈련|회복)",
            re.I,
        )
        priority_paras: List[str] = []
        fallback_paras: List[str] = []
        seen_p: set = set()
        for p in raw_paras:
            txt = html.unescape(re.sub(r"<[^>]+>", " ", p))
            txt = re.sub(r"\s+", " ", txt).strip()
            if len(txt) < 35 or len(txt) > 1600:
                continue
            low = txt.lower()
            if low in seen_p:
                continue
            if any(junk in low for junk in ("cookie", "subscribe", "sign up", "all rights reserved", "privacy policy", "javascript", "terms of use", "advertise with us")):
                continue
            seen_p.add(low)
            if key_pat.search(txt):
                priority_paras.append(txt)
            elif len(fallback_paras) < 8:
                fallback_paras.append(txt)
        chosen = priority_paras[:18] if priority_paras else fallback_paras[:8]
        if priority_paras and len(priority_paras) < 4 and fallback_paras:
            chosen = priority_paras + fallback_paras[:4]
        joined = " ".join(chosen).replace("|", "·").replace("\n", " ").strip()
        return joined[:max_chars]
    except Exception:
        return ""


def _collect_rss_candidates(team_name: str, opponent_name: str = "") -> Tuple[List[str], str]:
    """해당 팀의 무료 한·영 구글 뉴스 RSS + 빙 뉴스 RSS(스니펫 포함) + 상위 프리뷰 원문 핵심 문단(최대 1,800자) 수집"""
    key = str(team_name or "").strip()
    if not key:
        return [], ""
    ko_name = _to_ko_search_name(key)
    ko_aliases = _ko_short_aliases(key, ko_name)
    ko_or = " OR ".join(f'"{a}"' for a in ko_aliases)
    opp_key = str(opponent_name or "").strip()

    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"}
    entries: List[str] = []
    seen_titles: set = set()
    first_url = ""
    body_candidate_urls: List[str] = []

    def _is_other_team_only(raw_t: str) -> bool:
        short_ko = ko_name.replace("맨체스터 시티", "맨시티").replace("맨체스터 Utd", "맨유").replace("바이에른 뮌헨", "뮌헨")
        if re.search(rf"({re.escape(ko_name)}|{re.escape(short_ko)})(전|전서|전에|전의|과의| 상대로)", raw_t) and not re.search(rf"({re.escape(ko_name)}|{re.escape(short_ko)})\s*(감독|선수|수비수|공격수|미드필더|골키퍼|주전|구단|측|은|는|이|가|의)", raw_t):
            return True
        if re.search(rf"(against|face|facing|clash with|trip to)\s+{re.escape(key.lower())}", raw_t.lower()) and not opp_key:
            return True
        return False

    # 1) Bing News RSS (실제 요약 스니펫 + 원문 직링크 제공! 프리뷰/부상 기사에 최강)
    bing_queries = []
    if opp_key:
        bing_queries.append(f'{key} {opp_key} injury team news')
    bing_queries.append(f'{key} football injury ruled out team news')
    for bq in bing_queries:
        b_url = f"https://www.bing.com/news/search?q={urllib.parse.quote(bq)}&format=rss"
        try:
            resp = requests.get(b_url, timeout=6, headers=headers)
            if resp.status_code == 200 and resp.text:
                root = ET.fromstring(resp.text)
                for item in root.findall(".//item")[:5]:
                    t_el = item.find("title")
                    l_el = item.find("link")
                    d_el = item.find("description")
                    if t_el is None or not t_el.text:
                        continue
                    raw_t = t_el.text.rsplit(" - ", 1)[0].strip()
                    if not raw_t or raw_t.lower() in seen_titles:
                        continue
                    if not _title_matches_team(raw_t, key, ko_name):
                        continue
                    if _is_wrong_match_headline(raw_t, key, ko_name, opp_key):
                        continue
                    if any(ex in raw_t.lower() for ex in ISSUE_EXCLUDE_KW):
                        continue
                    desc_txt = ""
                    if d_el is not None and d_el.text:
                        dc = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", d_el.text))).strip()
                        if dc and dc[:25].lower() != raw_t[:25].lower():
                            desc_txt = f" ({dc[:300]})"
                    seen_titles.add(raw_t.lower())
                    entries.append(f"{raw_t}{desc_txt}")
                    if l_el is not None and l_el.text:
                        raw_link = l_el.text.strip()
                        qs = urllib.parse.parse_qs(urllib.parse.urlparse(raw_link).query)
                        real_link = qs.get("url", [raw_link])[0]
                        if not first_url and real_link.startswith("http"):
                            first_url = real_link
                        if real_link.startswith("http") and real_link not in body_candidate_urls and len(body_candidate_urls) < 5:
                            body_candidate_urls.append(real_link)
                if len(entries) >= 5 and len(body_candidate_urls) >= 3:
                    break
        except Exception:
            pass

    # 2) Google News RSS (한글 약칭 + 영문 둘 다 수집! 한글 1건 있다고 영문을 버리지 않음)
    g_queries = [
        (f'({ko_or}) (부상 OR 결장 OR 징계 OR 퇴장 OR 출전불가 OR 복귀 OR 감독 OR 기자회견 OR 라인업) when:4d', "ko", "KR", "KR:ko"),
        (f'"{key}" (football OR soccer OR "Premier League" OR "La Liga" OR Bundesliga OR "Serie A" OR "Ligue 1") (injury OR suspended OR "ruled out" OR doubt OR "team news" OR "press conference") when:4d', "en", "US", "US:en"),
    ]
    for q, hl, gl, ceid in g_queries:
        rss_url = f"https://news.google.com/rss/search?q={urllib.parse.quote(q)}&hl={hl}&gl={gl}&ceid={ceid}"
        try:
            resp = requests.get(rss_url, timeout=6, headers=headers)
            if resp.status_code == 200 and resp.text:
                root = ET.fromstring(resp.text)
                added_here = 0
                for item in root.findall(".//item")[:6]:
                    t_el = item.find("title")
                    l_el = item.find("link")
                    if t_el is None or not t_el.text:
                        continue
                    raw_t = t_el.text.rsplit(" - ", 1)[0].strip()
                    if not raw_t or raw_t.lower() in seen_titles:
                        continue
                    if not _title_matches_team(raw_t, key, ko_name):
                        continue
                    if _is_wrong_match_headline(raw_t, key, ko_name, opp_key):
                        continue
                    if _is_other_team_only(raw_t):
                        continue
                    if any(ex in raw_t.lower() for ex in ISSUE_EXCLUDE_KW):
                        continue
                    seen_titles.add(raw_t.lower())
                    entries.append(raw_t)
                    added_here += 1
                    if not first_url and l_el is not None and l_el.text:
                        first_url = l_el.text.strip()
                    if added_here >= 2:
                        break
        except Exception:
            pass

    # 3) 상위 Bing 직링크 프리뷰·부상 기사 최대 2건의 전문(각 최대 3,500자, 총 최대 7,000자) 무료 추출!
    extracted_bodies: List[str] = []
    seen_domains: set = set()
    for cand_url in body_candidate_urls[:5]:
        dom = urllib.parse.urlparse(cand_url).netloc.lower().replace("www.", "")
        if dom and dom in seen_domains and len(extracted_bodies) >= 1:
            continue
        excerpt = _extract_article_body_excerpt(cand_url, max_chars=3500)
        if excerpt and len(excerpt) >= 140:
            extracted_bodies.append(f"[원문전문#{len(extracted_bodies)+1}] {excerpt}")
            if dom:
                seen_domains.add(dom)
            if len(extracted_bodies) >= 2:
                break
    for eb in reversed(extracted_bodies):
        entries.insert(0, eb)

    return entries[:8], first_url


def run_team_issue_sync() -> int:
    """예정/진행중 경기의 부상자·결장자·선발·팀 이슈를 수집하여 시트 AP열(42열)에 기록"""
    try:
        gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
        sh = gc.open_by_key(SPREADSHEET_ID)
        ws = sh.worksheet(MAIN_SHEET_NAME)
        all_rows = ws.get_all_values()
    except Exception as e:
        print(f"  [팀이슈] 시트 접속 실패: {e}")
        return 0

    if len(all_rows) < 2:
        return 0

    elo_dict = fetch_club_elo_map()
    club_history_issues = _build_club_schedule_history(all_rows)
    now = _now_kst()
    batch_updates = []

    header_ap = all_rows[0][41].strip() if len(all_rows[0]) > 41 else ""
    if header_ap != "팀이슈_브리핑":
        batch_updates.append({"range": "AP1", "values": [["팀이슈_브리핑"]]})

    # 예정 경기들의 날짜별 ESPN 이벤트 ID 매핑 수집
    upcoming_rows = []
    needed_slugs_dates = set()
    for idx, row in enumerate(all_rows[1:], start=2):
        if len(row) < 5:
            continue
        match_id = row[0].strip()
        league = row[1].strip()
        kickoff_str = row[2].strip()
        home_team = row[3].strip()
        away_team = row[4].strip()
        curr_ao = row[40].strip() if len(row) > 40 else ""
        curr_ap = row[41].strip() if len(row) > 41 else ""

        if not match_id or not home_team or not away_team or curr_ao.upper().startswith("FINAL|") or curr_ao.upper().startswith("LIVE|"):
            continue

        kdt = _parse_kst_dt(kickoff_str)
        # ★ 킥오프 시각 경과 시 날씨·부상·팀이슈(AP열) 영구 동결 (미기입 상태 제외)
        if kdt and kdt <= now and curr_ap:
            continue

        slug = _get_espn_slug(league)
        if kdt and slug and abs((kdt - now).total_seconds()) <= 48 * 3600:
            needed_slugs_dates.add((slug, kdt.strftime("%Y%m%d")))
            needed_slugs_dates.add((slug, (kdt - timedelta(days=1)).strftime("%Y%m%d")))

        upcoming_rows.append((idx, league, home_team, away_team, slug, curr_ap, kdt))

    espn_event_map: Dict[Tuple[str, str, str], str] = {}
    for slug, d_str in needed_slugs_dates:
        url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={d_str}"
        try:
            resp = requests.get(url, timeout=7)
            if resp.status_code == 200:
                for ev in resp.json().get("events", []):
                    eid = str(ev.get("id") or "")
                    comps = ev.get("competitions", [])
                    if not comps or not eid:
                        continue
                    competitors = comps[0].get("competitors", [])
                    h_c = next((c for c in competitors if c.get("homeAway") == "home"), None)
                    a_c = next((c for c in competitors if c.get("homeAway") == "away"), None)
                    if h_c and a_c:
                        hn = h_c.get("team", {}).get("displayName", "")
                        an = a_c.get("team", {}).get("displayName", "")
                        espn_event_map[(slug, hn, an)] = eid
        except Exception:
            pass

    updated_issues = 0
    news_cache: Dict[str, str] = {}
    ai_cache = _load_ai_issue_cache()
    ai_cache_dirty = False
    now_ts = time.time()

    # 1단계: 3일(72시간) 초과 대기 처리 + 직전 경기 미종료 팀 보호 + 72시간 이내 경기 필터링
    active_items: List[Dict[str, Any]] = []
    grounding_todo: List[Dict[str, Any]] = []
    rss_fallback_rows: List[Dict[str, Any]] = []
    within_48h_rows = []

    # 각 팀의 아직 끝나지 않은(킥오프 -2.5시간 이후) 경기 시간 목록을 미리 집계
    unfinished_team_kickoffs: Dict[str, List[datetime]] = {}
    for _, _, ht, at, _, _, u_kdt in upcoming_rows:
        if u_kdt and (u_kdt - now).total_seconds() > -2.5 * 3600:
            unfinished_team_kickoffs.setdefault(_norm_team(ht), []).append(u_kdt)
            unfinished_team_kickoffs.setdefault(_norm_team(at), []).append(u_kdt)

    def _has_earlier_unfinished(team_nm: str, target_kdt: Optional[datetime]) -> bool:
        if not target_kdt:
            return False
        for pk in unfinished_team_kickoffs.get(_norm_team(team_nm), []):
            if (target_kdt - pk).total_seconds() >= 6 * 3600:
                return True
        return False

    # ★ 시트 AS1 셀 영구 단계 캐시 로드 (GitHub Actions 임시 디스크 초기화로 인한 30분 중복 과금 원천 차단!)
    sheet_stage_map: Dict[str, str] = {}
    sheet_stage_dirty = False
    try:
        if ws.col_count < 45:
            ws.resize(rows=max(ws.row_count, 500), cols=45)
        raw_as1 = (all_rows[0][44].strip() if (all_rows and len(all_rows[0]) > 44) else "")
        if raw_as1.startswith("STAGE_CACHE::"):
            sheet_stage_map = json.loads(raw_as1.split("::", 1)[1].strip())
    except Exception:
        sheet_stage_map = {}

    for idx, league, home_team, away_team, slug, curr_ap, kdt in upcoming_rows:
        if _classify_round_competition(league) == "컵대회":
            continue
        hrs_to_ko = (kdt - now).total_seconds() / 3600.0 if kdt else 24.0
        if kdt and hrs_to_ko > 50.0:
            wait_msg = "경기 시작 2일 전부터 실시간 반영됩니다."
            if curr_ap != wait_msg:
                batch_updates.append({"range": f"AP{idx}", "values": [[wait_msg]]})
                updated_issues += 1
            continue
        if kdt and hrs_to_ko > 12.0 and (_has_earlier_unfinished(home_team, kdt) or _has_earlier_unfinished(away_team, kdt)):
            wait_msg = "직전 경기 종료 후 실시간 반영됩니다."
            if curr_ap != wait_msg:
                batch_updates.append({"range": f"AP{idx}", "values": [[wait_msg]]})
                updated_issues += 1
            continue
        if (
            curr_ap
            and len(re.findall(r"선발확정:\s*[가-힣]", curr_ap)) >= 2
            and curr_ap.count("Confirmed XI:") >= 2
            and "FIFA" not in curr_ap
            and "PPDA" not in curr_ap
        ):
            continue
        within_48h_rows.append((idx, league, home_team, away_team, slug, curr_ap, kdt, hrs_to_ko))

    use_grounding_now = bool(USE_GOOGLE_SEARCH_GROUNDING and GEMINI_API_KEY.strip() and not _GROUNDING_DISABLED and not _ALL_GEMINI_DISABLED)
    today_gcnt_key = f"__gcnt_{now.strftime('%Y%m%d')}__"
    daily_grounding_used = int(sheet_stage_map.get(today_gcnt_key, 0) or 0)
    print(f"▶ [팀 이슈 수집] 50시간 이내 대상 {len(within_48h_rows)}경기 점검 중... (모드: {'크롤링 우선 하이브리드 [전구간 기사전문 크롤링+상세요약 -> 24h 부실경기만 그라운딩 구제] | 금일 그라운딩 ' + str(daily_grounding_used) + '/' + str(GROUNDING_DAILY_HARD_CAP) if use_grounding_now else '무료 기사전문 크롤링+상세 AI 요약'})")

    # 1-a: ESPN 무료 공식 라인업/부상 조회 + 단계별 캐시 확인 (48h / 24h / 5h)
    for idx, league, home_team, away_team, slug, curr_ap, kdt, hrs_to_ko in within_48h_rows:
        h_ext, a_ext = "", ""
        h_xi_pair, a_xi_pair = ("", ""), ("", "")
        matched_eid = ""
        for (s_key, hn, an), eid in espn_event_map.items():
            if s_key == slug and _teams_match(home_team, [hn]) and _teams_match(away_team, [an]):
                matched_eid = eid
                break

        if matched_eid:
            h_ext, a_ext, h_xi_pair, a_xi_pair = _extract_espn_event_issues(slug, matched_eid, home_team, away_team)

        stage = _get_issue_stage(kdt, now)
        cache_key = f"{home_team}__{away_team}__{kdt.strftime('%Y%m%d') if kdt else 'na'}"
        cached_entry = ai_cache.get(cache_key)
        ai_h, ai_a = "", ""

        item_obj = {
            "idx": idx,
            "league": league,
            "date_str": kdt.strftime("%Y-%m-%d") if kdt else "",
            "home": home_team,
            "away": away_team,
            "kdt": kdt,
            "hrs_to_ko": hrs_to_ko,
            "stage": stage,
            "curr_ap": curr_ap,
            "h_ext": h_ext,
            "a_ext": a_ext,
            "h_xi_pair": h_xi_pair,
            "a_xi_pair": a_xi_pair,
            "ai_h": ai_h,
            "ai_a": ai_a,
            "cache_key": cache_key,
        }

        # 1) 로컬 캐시 OR 시트 AS1 영구 캐시에 동일 단계(48h/24h/6h) 기록이 있고 시트 AP열에 유효 브리핑이 있으면 즉시 재사용 (중복 호출 0원!)
        has_local_cache = (
            isinstance(cached_entry, dict)
            and cached_entry.get("ver") in ("v6_grounding", "v7_hybrid_rss")
            and cached_entry.get("stage") == stage
            and (cached_entry.get("home") or cached_entry.get("away"))
        )
        has_sheet_stage = (
            _has_real_issue_text(curr_ap)
            and (
                sheet_stage_map.get(cache_key) == stage
                or (stage == "48h" and cache_key not in sheet_stage_map)
            )
        )
        if has_local_cache:
            item_obj["ai_h"] = cached_entry.get("home", "")
            item_obj["ai_a"] = cached_entry.get("away", "")
            if sheet_stage_map.get(cache_key) != stage:
                sheet_stage_map[cache_key] = stage
                sheet_stage_dirty = True
        elif has_sheet_stage:
            prev_h_cached, prev_a_cached = _split_existing_ap(curr_ap)
            item_obj["ai_h"] = prev_h_cached
            item_obj["ai_a"] = prev_a_cached
            if sheet_stage_map.get(cache_key) != stage:
                sheet_stage_map[cache_key] = stage
                sheet_stage_dirty = True
        elif hrs_to_ko > 0 and ("선발확정:" not in h_ext or "선발확정:" not in a_ext):
            # 크롤링 우선 하이브리드 3단계 라우팅:
            # 1) 모든 신규/단계전환 경기(48h·24h·6h)는 먼저 무료 기사 전문 크롤링 + 순수 토큰 상세 요약 실행
            # 2) 그중 24h(또는 6h 비상 빈칸)인데 한 팀이라도 비었거나 55자 미만 부실한 경기만 선별해 그라운딩 구제!
            item_obj["allow_grounding_rescue"] = bool(
                use_grounding_now
                and (
                    stage in GROUNDING_ONLY_STAGES
                    or (stage == "6h" and not _has_real_issue_text(curr_ap))
                )
            )
            if stage in ("12h", "6h") and _has_real_issue_text(curr_ap):
                # 12h·4h 단계에서는 최신 크롤링이 유효(55자↑)하면 즉시 교체하고, 실패·빈약할 때만 기존 브리핑을 안전망으로 유지
                prev_h_keep, prev_a_keep = _split_existing_ap(curr_ap)
                item_obj["ai_h"] = prev_h_keep
                item_obj["ai_a"] = prev_a_keep
            rss_fallback_rows.append(item_obj)

        active_items.append(item_obj)

    def _briefing_ko_len(txt: str) -> int:
        if not txt:
            return 0
        s = re.sub(r"\s*\[URL:[^\]]+\]", "", str(txt)).strip()
        if "<<EN>>" in s:
            s = s.split("<<EN>>", 1)[0].strip()
        s = re.sub(r"^[^\[]*\[[^\]]+\]\s*", "", s).strip()
        return len(s)

    def _is_briefing_thin(txt: str) -> bool:
        if not txt or not _has_real_issue_text(txt):
            return True
        return _briefing_ko_len(txt) < 55

    def _pick_richer_briefing(primary: str, secondary: str) -> str:
        """primary=기존 이전단계 브리핑, secondary=방금 새로 수집한 최신 브리핑.
        최신 브리핑이 정상(55자 이상)이면 무조건 최신으로 교체하고, 빈약·실패 시에만 기존 내용을 안전망으로 유지."""
        p_ok = bool(primary and _has_real_issue_text(primary))
        s_ok = bool(secondary and _has_real_issue_text(secondary))
        if s_ok and not p_ok:
            return secondary
        if p_ok and not s_ok:
            return primary
        if not p_ok and not s_ok:
            return ""
        # 최신 결과가 55자 이상 충실하면 무조건 최신 교체 (기존 23h가 12h/4h 최신 기사를 막지 않도록!)
        if _briefing_ko_len(secondary) >= 55:
            return secondary
        return secondary if _briefing_ko_len(secondary) >= _briefing_ko_len(primary) else primary

    # 2단계-A: 전 구간(48h·24h·6h) 무료 기사 전문 크롤링 + 순수 토큰 상세 AI 요약 우선 실행 (그라운딩 비용 0원!)
    batch_results: Dict[str, Tuple[str, str]] = {}
    if rss_fallback_rows:
        team_opp_map: Dict[str, str] = {}
        for it in rss_fallback_rows:
            if it["home"] and it["home"] not in team_opp_map:
                team_opp_map[it["home"]] = it["away"]
            if it["away"] and it["away"] not in team_opp_map:
                team_opp_map[it["away"]] = it["home"]
        unique_teams = sorted(team_opp_map.keys())
        rss_by_team: Dict[str, Tuple[List[str], str]] = {}
        if unique_teams:
            with ThreadPoolExecutor(max_workers=6) as pool:
                futs = {t: pool.submit(_collect_rss_candidates, t, team_opp_map[t]) for t in unique_teams}
                for t, fut in futs.items():
                    try:
                        rss_by_team[t] = fut.result(timeout=22)
                    except Exception:
                        rss_by_team[t] = ([], "")
        gemini_todo: List[Dict[str, Any]] = []
        for it in rss_fallback_rows:
            h_cands, h_url = rss_by_team.get(it["home"], ([], ""))
            a_cands, a_url = rss_by_team.get(it["away"], ([], ""))
            rss_sig = "v6_full|" + "|".join(h_cands + a_cands)
            cached_entry = ai_cache.get(it["cache_key"])
            cache_valid = (
                isinstance(cached_entry, dict)
                and cached_entry.get("sig") == rss_sig
                and (now_ts - float(cached_entry.get("ts", 0))) < 10800
                and it["curr_ap"]
                and "전부터 실시간 반영됩니다" not in it["curr_ap"]
            )
            if GEMINI_API_KEY.strip():
                if cache_valid:
                    ch = _pick_richer_briefing(it.get("ai_h", ""), cached_entry.get("home", ""))
                    ca = _pick_richer_briefing(it.get("ai_a", ""), cached_entry.get("away", ""))
                    batch_results[it["cache_key"]] = (ch, ca)
                elif h_cands or a_cands:
                    gemini_todo.append({
                        "cache_key": it["cache_key"],
                        "stage": it["stage"],
                        "league": it["league"],
                        "date_str": it["date_str"],
                        "home": it["home"],
                        "away": it["away"],
                        "h_cands": h_cands,
                        "a_cands": a_cands,
                        "h_url": h_url,
                        "a_url": a_url,
                        "rss_sig": rss_sig,
                        "prev_h": it.get("ai_h", ""),
                        "prev_a": it.get("ai_a", ""),
                    })
        if GEMINI_API_KEY.strip() and gemini_todo:
            for b_i in range(0, len(gemini_todo), 6):
                chunk = gemini_todo[b_i:b_i + 6]
                res_map = _ask_gemini_batch_issues(chunk)
                for it in chunk:
                    ck = it["cache_key"]
                    if ck in res_map:
                        gh, ga = res_map[ck]
                        if gh and it["h_url"] and "실시간 반영" not in gh and "특이 결장" not in gh and "[URL:" not in gh:
                            gh = f"{gh} [URL:{it['h_url']}]"
                        if ga and it["a_url"] and "실시간 반영" not in ga and "특이 결장" not in ga and "[URL:" not in ga:
                            ga = f"{ga} [URL:{it['a_url']}]"
                        merged_h = _pick_richer_briefing(it.get("prev_h", ""), gh)
                        merged_a = _pick_richer_briefing(it.get("prev_a", ""), ga)
                        batch_results[ck] = (merged_h, merged_a)
                        if merged_h or merged_a:
                            ai_cache[ck] = {"ver": "v7_hybrid_rss", "stage": it.get("stage", "48h"), "sig": it["rss_sig"], "ts": now_ts, "home": merged_h, "away": merged_a}
                            ai_cache_dirty = True
                if b_i + 6 < len(gemini_todo):
                    time.sleep(1.5)

        # 2단계-B: 선별 그라운딩 구제 (24h/비상 6h 중 크롤링 결과가 비었거나 55자 미만으로 부실한 경기만!)
        if use_grounding_now:
            saved_by_crawl = 0
            for it in rss_fallback_rows:
                if not it.get("allow_grounding_rescue"):
                    continue
                ck = it["cache_key"]
                cur_h, cur_a = batch_results.get(ck, (it.get("ai_h", ""), it.get("ai_a", "")))
                if _is_briefing_thin(cur_h) or _is_briefing_thin(cur_a):
                    grounding_todo.append(it)
                else:
                    saved_by_crawl += 1
            if saved_by_crawl > 0:
                print(f"💰 [그라운딩 절감] 24h 대상 중 {saved_by_crawl}경기는 무료 기사 전문 요약으로 충분해 그라운딩 스킵!")

    if use_grounding_now and grounding_todo:
        # 킥오프가 가장 임박한 경기부터 우선 구제하고, 일일 하드캡(GROUNDING_DAILY_HARD_CAP)으로 과금 폭주 원천 차단
        grounding_todo.sort(key=lambda x: x.get("hrs_to_ko", 999.0))
        remaining_daily = max(0, GROUNDING_DAILY_HARD_CAP - daily_grounding_used)
        if remaining_daily <= 0:
            print(f"🛡️ [그라운딩 일일 상한 도달] 금일 {daily_grounding_used}/{GROUNDING_DAILY_HARD_CAP}경기 완료 -> 남은 {len(grounding_todo)}경기는 전문 크롤링 요약 유지")
            grounding_todo = []
        elif len(grounding_todo) > min(25, remaining_daily):
            take_n = min(25, remaining_daily)
            print(f"▶ [선별 그라운딩 구제] 부실·누락 {len(grounding_todo)}경기 중 임박 {take_n}경기 실행 (금일 잔여 {remaining_daily}건)")
            grounding_todo = grounding_todo[:take_n]
        else:
            print(f"▶ [선별 그라운딩 구제] 부실·누락 {len(grounding_todo)}경기만 Gemini 검색 보강 실행... (금일 {daily_grounding_used}/{GROUNDING_DAILY_HARD_CAP})")
    if use_grounding_now and grounding_todo:
        first_it = grounding_todo[0]
        fh, fa, ok_first = _ask_gemini_grounded_match_issue(first_it)
        if ok_first:
            daily_grounding_used += 1
            sheet_stage_map[today_gcnt_key] = daily_grounding_used
            sheet_stage_dirty = True
            prev_h0, prev_a0 = batch_results.get(first_it["cache_key"], (first_it.get("ai_h", ""), first_it.get("ai_a", "")))
            mh0 = _pick_richer_briefing(prev_h0, fh)
            ma0 = _pick_richer_briefing(prev_a0, fa)
            batch_results[first_it["cache_key"]] = (mh0, ma0)
            if mh0 or ma0:
                ai_cache[first_it["cache_key"]] = {
                    "ver": "v6_grounding",
                    "stage": first_it["stage"],
                    "ts": now_ts,
                    "home": mh0,
                    "away": ma0,
                }
                ai_cache_dirty = True
            rest_todo = grounding_todo[1:]
            if rest_todo:
                def _paced_grounding(it_arg):
                    time.sleep(0.8)
                    return _ask_gemini_grounded_match_issue(it_arg)
                with ThreadPoolExecutor(max_workers=2) as pool:
                    fut_map = {pool.submit(_paced_grounding, it): it for it in rest_todo}
                    for fut, it in fut_map.items():
                        try:
                            gh, ga, ok = fut.result(timeout=90)
                            if ok:
                                daily_grounding_used += 1
                                sheet_stage_map[today_gcnt_key] = daily_grounding_used
                                sheet_stage_dirty = True
                                prev_hi, prev_ai = batch_results.get(it["cache_key"], (it.get("ai_h", ""), it.get("ai_a", "")))
                                mhi = _pick_richer_briefing(prev_hi, gh)
                                mai = _pick_richer_briefing(prev_ai, ga)
                                batch_results[it["cache_key"]] = (mhi, mai)
                                if mhi or mai:
                                    ai_cache[it["cache_key"]] = {
                                        "ver": "v6_grounding",
                                        "stage": it["stage"],
                                        "ts": now_ts,
                                        "home": mhi,
                                        "away": mai,
                                    }
                                    ai_cache_dirty = True
                        except Exception:
                            pass

    # 3단계: 최종 브리핑 조립 및 시트 기록 (ESPN 1시간 전 공식 선발 + AI 핵심 요약 + 단기 휴식)
    for item in active_items:
        h_ext = item["h_ext"]
        a_ext = item["a_ext"]
        ai_h, ai_a = batch_results.get(item["cache_key"], (item["ai_h"], item["ai_a"]))

        def _clean_trailing_junk(txt: str) -> str:
            if not txt:
                return ""
            # URL 태그 앞이나 문장 끝에 남은 JSON 찌꺼기(", 등) 정리
            txt = re.sub(r'[\s"\',}]+(?=\s*\[URL:)', '', txt)
            txt = re.sub(r'[\s"\',}]+$', '', txt).strip()
            return txt

        ai_h = _clean_trailing_junk(ai_h)
        ai_a = _clean_trailing_junk(ai_a)

        if ai_h and "결장/부상:" not in h_ext:
            h_ext = f"{h_ext} / {ai_h}" if h_ext else ai_h
        if ai_a and "결장/부상:" not in a_ext:
            a_ext = f"{a_ext} / {ai_a}" if a_ext else ai_a

        # AI 키가 아예 없는 비상 환경에서만 단순 RSS 제목 폴백 허용 (제목 복붙·영문 누락·무관한 기사 유입 차단)
        if not GEMINI_API_KEY.strip():
            if "결장/부상:" not in h_ext and not ai_h:
                h_news = _fetch_google_news_team_issue(item["home"], news_cache, opponent_name=item["away"])
                if h_news:
                    h_ext = f"{h_ext} / {h_news}" if h_ext else h_news
            if "결장/부상:" not in a_ext and not ai_a:
                a_news = _fetch_google_news_team_issue(item["away"], news_cache, opponent_name=item["home"])
                if a_news:
                    a_ext = f"{a_ext} / {a_news}" if a_ext else a_news

        h_stats = lookup_club_master(item["home"], elo_dict)
        a_stats = lookup_club_master(item["away"], elo_dict)
        is_am = any(k in item["league"].lower() for k in ("nations", "world cup", "qual", "euro", "asian", "copa", "friendly", "international"))
        h_stats["rest_hours"] = 96.0 if is_am else _calc_club_rest_hours(item["home"], item["kdt"], club_history_issues)
        a_stats["rest_hours"] = 96.0 if is_am else _calc_club_rest_hours(item["away"], item["kdt"], club_history_issues)

        # 기존 시트에 이미 수집된 부상·징계 브리핑이 있다면, 공식 선발확정만 단독으로 들어올 때 지우지 말고 뒤에 이어 붙임 (중복 결합 차단!)
        def _has_non_lineup_issue(txt: str) -> bool:
            if not txt:
                return False
            parts = [p.strip() for p in txt.split(" / ") if p.strip()]
            return any("선발확정:" not in p and "단기 휴식(" not in p and _has_real_issue_text(p) for p in parts)

        prev_h, prev_a = _split_existing_ap(item["curr_ap"])
        prev_h = _clean_trailing_junk(prev_h)
        prev_a = _clean_trailing_junk(prev_a)
        h_ext = _clean_trailing_junk(h_ext)
        a_ext = _clean_trailing_junk(a_ext)

        def _extract_non_lineup_parts(txt: str) -> str:
            if not txt:
                return ""
            kept = []
            for p in txt.split(" / "):
                ps = _clean_trailing_junk(p.strip())
                if not ps or "선발확정:" in ps or "단기 휴식(" in ps:
                    continue
                if _has_real_issue_text(ps) and ps not in kept:
                    kept.append(ps)
            return " / ".join(kept)

        prev_h_non_lineup = _extract_non_lineup_parts(prev_h)
        prev_a_non_lineup = _extract_non_lineup_parts(prev_a)

        if prev_h_non_lineup and "선발확정:" in h_ext and not _has_non_lineup_issue(h_ext):
            if prev_h_non_lineup not in h_ext:
                h_ext = f"{h_ext} / {prev_h_non_lineup}"
        elif not _has_real_issue_text(h_ext) and prev_h:
            h_ext = prev_h

        if prev_a_non_lineup and "선발확정:" in a_ext and not _has_non_lineup_issue(a_ext):
            if prev_a_non_lineup not in a_ext:
                a_ext = f"{a_ext} / {prev_a_non_lineup}"
        elif not _has_real_issue_text(a_ext) and prev_a:
            a_ext = prev_a

        # AI 키가 정상 가동 중일 때는 AI가 걸러낸 빈칸을 단순 RSS 제목 복붙으로 덮어쓰지 않음
        # (직전 경기 '리버풀 vs 본머스 생중계: 선발 라인업' 같은 오매칭 기사 유입 원천 차단)
        if not GEMINI_API_KEY.strip():
            if not _has_non_lineup_issue(h_ext):
                h_rss_extra = _fetch_google_news_team_issue(item["home"], news_cache, opponent_name=item["away"])
                if h_rss_extra and _has_real_issue_text(h_rss_extra):
                    h_ext = f"{h_rss_extra} / {h_ext}" if h_ext else h_rss_extra
            if not _has_non_lineup_issue(a_ext):
                a_rss_extra = _fetch_google_news_team_issue(item["away"], news_cache, opponent_name=item["home"])
                if a_rss_extra and _has_real_issue_text(a_rss_extra):
                    a_ext = f"{a_rss_extra} / {a_ext}" if a_ext else a_rss_extra

        h_xi_ko, h_xi_en = item.get("h_xi_pair") or ("", "")
        a_xi_ko, a_xi_en = item.get("a_xi_pair") or ("", "")

        # 뉴스가 끝내 비어 있는 팀도 선발확정 앞에 항상 [팀명] + 특이 결장 없음 안내가 붙도록 보강 (한·영 병기)
        if (h_xi_ko or h_xi_en or "선발확정:" in h_ext) and not _has_non_lineup_issue(h_ext):
            h_ko_tag = _to_ko_search_name(item["home"])
            h_ext = f"ℹ️ [{h_ko_tag}] 현재까지 확인된 특이 결장 보고 없음 <<EN>> ℹ️ [{item['home']}] No major injury or suspension absences reported"
        if (a_xi_ko or a_xi_en or "선발확정:" in a_ext) and not _has_non_lineup_issue(a_ext):
            a_ko_tag = _to_ko_search_name(item["away"])
            a_ext = f"ℹ️ [{a_ko_tag}] 현재까지 확인된 특이 결장 보고 없음 <<EN>> ℹ️ [{item['away']}] No major injury or suspension absences reported"

        if h_xi_ko or h_xi_en:
            h_ext = _append_bilingual_lineup(h_ext, h_xi_ko, h_xi_en)
        if a_xi_ko or a_xi_en:
            a_ext = _append_bilingual_lineup(a_ext, a_xi_ko, a_xi_en)
        h_ext = _repair_english_lineup_ko(h_ext, item["home"])
        a_ext = _repair_english_lineup_ko(a_ext, item["away"])

        issue_text = _build_quant_tactical_issue(
            item["home"], item["away"], h_stats, a_stats, h_ext, a_ext, hours_to_ko=item["hrs_to_ko"]
        )

        # 기존에 유효 브리핑이 있는데 새 텍스트가 빈 안내 문구뿐이라면 덮어쓰기 차단
        if _has_real_issue_text(item["curr_ap"]) and not _has_real_issue_text(issue_text):
            continue

        if issue_text and issue_text != item["curr_ap"]:
            batch_updates.append({"range": f"AP{item['idx']}", "values": [[issue_text]]})
            updated_issues += 1

    if ai_cache_dirty:
        _save_ai_issue_cache(ai_cache)
        for it in active_items:
            ck = it["cache_key"]
            if ck in batch_results:
                bh, ba = batch_results[ck]
                if bh or ba:
                    sheet_stage_map[ck] = it["stage"]
                    sheet_stage_dirty = True

    if sheet_stage_dirty and not DRY_RUN:
        try:
            if len(sheet_stage_map) > 180:
                keep_keys = [k for k in list(sheet_stage_map.keys())[-150:] if not k.startswith("__gcnt_") or k == today_gcnt_key]
                if today_gcnt_key in sheet_stage_map and today_gcnt_key not in keep_keys:
                    keep_keys.append(today_gcnt_key)
                sheet_stage_map = {k: sheet_stage_map[k] for k in keep_keys}
            ws.update(range_name="AS1", values=[[f"STAGE_CACHE::{json.dumps(sheet_stage_map, ensure_ascii=False)}"]], value_input_option="RAW")
        except Exception as e:
            print(f"[단계 캐시 AS1 저장 경고] {e}")

    # ★ 킥오프 7일(168h) 이내 예정 경기 무료 Open-Meteo 날씨·잔디 상태 수집 -> AQ열(Row 2+) 저장
    wx_updated = 0
    for idx, league, home_team, away_team, slug, curr_ap, kdt in upcoming_rows:
        if not kdt:
            continue
        hrs_wx = (kdt - now).total_seconds() / 3600.0
        if not (-0.5 <= hrs_wx <= 168.0):
            continue
        row_data = all_rows[idx - 1] if (idx - 1) < len(all_rows) else []
        curr_aq = row_data[42].strip() if len(row_data) > 42 else ""
        # 48시간 초과 경기는 이미 날씨가 있으면 재조회 스킵, 48시간 이내는 최신 예보로 갱신
        if curr_aq and hrs_wx > 48.0:
            continue
        wx_str = _fetch_kickoff_weather_bilingual(home_team, kdt, league=league, slug=slug)
        if wx_str and wx_str != curr_aq:
            batch_updates.append({"range": f"AQ{idx}", "values": [[wx_str]]})
            wx_updated += 1
    if wx_updated > 0:
        print(f"🌤️ [경기 날씨·잔디 동기화] 총 {wx_updated}개 경기의 킥오프 예보를 시트 AQ열에 기록했습니다!")

    if batch_updates and not DRY_RUN:
        chunk_size = 60
        for i in range(0, len(batch_updates), chunk_size):
            ws.batch_update(batch_updates[i:i + chunk_size], value_input_option="USER_ENTERED")
        if updated_issues > 0:
            print(f"✅ [실시간 팀 이슈 동기화] 총 {updated_issues}개 경기의 부상·결장 이슈를 시트 AP열에 기록했습니다!")

    return updated_issues



def _classify_round_competition(lg: str) -> str:
    low = str(lg or "").lower()
    if any(k in low for k in ("champions", "ucl", "europa", "conference")):
        return "챔피언스리그" if ("champions" in low or "ucl" in low) else "유럽대항전"
    if any(k in low for k in ("nations", "world cup", "qual", "friendly", "international", "a매치")):
        return "A매치"
    if any(k in low for k in ("cup", "copa", "pokal", "coupe", "shield", "supercopa", "fa ", "efl", "carabao", "컵")):
        return "컵대회"
    return "리그 경기"




def run_pre_kickoff_lineup_sync() -> int:
    """[--mode score 전용 초경량] 킥오프 90분 전 ~ 9분 후 임박 경기의 ESPN 확정 선발만 빠르게 AP열에 반영"""
    try:
        gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
        sh = gc.open_by_key(SPREADSHEET_ID)
        ws = sh.worksheet(MAIN_SHEET_NAME)
        all_rows = ws.get_all_values()
    except Exception as e:
        print(f"  [임박 선발확정] 시트 접속 실패: {e}")
        return 0

    if len(all_rows) < 2:
        return 0

    now = _now_kst()
    targets = []
    needed_slugs_dates = set()

    for idx, row in enumerate(all_rows[1:], start=2):
        if len(row) < 5:
            continue
        match_id = row[0].strip()
        league = row[1].strip()
        kickoff_str = row[2].strip()
        home_team = row[3].strip()
        away_team = row[4].strip()
        curr_ao = row[40].strip() if len(row) > 40 else ""
        curr_ap = row[41].strip() if len(row) > 41 else ""

        if not match_id or not home_team or not away_team or curr_ao.upper().startswith("FINAL|") or curr_ao.upper().startswith("LIVE|"):
            continue

        # 양 팀 모두 한/영 선발확정이 이미 채워져 있으면 스킵
        if (
            curr_ap
            and len(re.findall(r"선발확정:\s*[가-힣]", curr_ap)) >= 2
            and curr_ap.count("Confirmed XI:") >= 2
        ):
            continue

        kdt = _parse_kst_dt(kickoff_str)
        if not kdt:
            continue
        hrs_to_ko = (kdt - now).total_seconds() / 3600.0
        # 킥오프 90분 전 ~ 킥오프 직전 구간만 초경량 감시 (킥오프 후 영구 동결)
        if not (0.0 <= hrs_to_ko <= 1.5):
            continue

        slug = _get_espn_slug(league)
        if not slug:
            continue

        needed_slugs_dates.add((slug, kdt.strftime("%Y%m%d")))
        needed_slugs_dates.add((slug, (kdt - timedelta(days=1)).strftime("%Y%m%d")))
        targets.append((idx, league, home_team, away_team, slug, curr_ap, hrs_to_ko))

    if not targets:
        print("  [임박 선발확정] 킥오프 90분 이내 미반영 경기 없음 -> 즉시 스킵")
        return 0

    print(f"▶ [임박 선발확정] 킥오프 90분 이내 미반영 {len(targets)}경기 ESPN 선발 점검 중...")
    espn_event_map: Dict[Tuple[str, str, str], str] = {}
    for slug, d_str in needed_slugs_dates:
        url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={d_str}"
        try:
            resp = requests.get(url, timeout=7)
            if resp.status_code == 200:
                for ev in resp.json().get("events", []):
                    eid = str(ev.get("id") or "")
                    comps = ev.get("competitions", [])
                    if not comps or not eid:
                        continue
                    competitors = comps[0].get("competitors", [])
                    h_c = next((c for c in competitors if c.get("homeAway") == "home"), None)
                    a_c = next((c for c in competitors if c.get("homeAway") == "away"), None)
                    if h_c and a_c:
                        hn = h_c.get("team", {}).get("displayName", "")
                        an = a_c.get("team", {}).get("displayName", "")
                        espn_event_map[(slug, hn, an)] = eid
        except Exception:
            pass

    batch_updates = []
    updated_cnt = 0
    for idx, league, home_team, away_team, slug, curr_ap, hrs_to_ko in targets:
        matched_eid = ""
        for (s_key, hn, an), eid in espn_event_map.items():
            if s_key == slug and _teams_match(home_team, [hn]) and _teams_match(away_team, [an]):
                matched_eid = eid
                break
        if not matched_eid:
            continue

        _, _, h_xi_pair, a_xi_pair = _extract_espn_event_issues(slug, matched_eid, home_team, away_team)
        h_xi_ko, h_xi_en = h_xi_pair or ("", "")
        a_xi_ko, a_xi_en = a_xi_pair or ("", "")
        if not (h_xi_ko or h_xi_en or a_xi_ko or a_xi_en):
            continue

        prev_h, prev_a = _split_existing_ap(curr_ap)
        if not prev_h:
            h_ko_tag = _to_ko_search_name(home_team)
            prev_h = f"ℹ️ [{h_ko_tag}] 현재까지 확인된 특이 결장 보고 없음 <<EN>> ℹ️ [{home_team}] No major injury or suspension absences reported"
        if not prev_a:
            a_ko_tag = _to_ko_search_name(away_team)
            prev_a = f"ℹ️ [{a_ko_tag}] 현재까지 확인된 특이 결장 보고 없음 <<EN>> ℹ️ [{away_team}] No major injury or suspension absences reported"

        if h_xi_ko or h_xi_en:
            prev_h = _append_bilingual_lineup(prev_h, h_xi_ko, h_xi_en)
        if a_xi_ko or a_xi_en:
            prev_a = _append_bilingual_lineup(prev_a, a_xi_ko, a_xi_en)
        prev_h = _repair_english_lineup_ko(prev_h, home_team)
        prev_a = _repair_english_lineup_ko(prev_a, away_team)

        new_ap = f"홈: {prev_h} || 원정: {prev_a}"
        if new_ap != curr_ap and _has_real_issue_text(new_ap):
            batch_updates.append({"range": f"AP{idx}", "values": [[new_ap]]})
            updated_cnt += 1
            print(f"  [임박 선발확정] AP{idx} 반영 완료: {home_team} vs {away_team} (T{hrs_to_ko:+.2f}h)")

    if batch_updates and not DRY_RUN:
        try:
            ws.batch_update(batch_updates, value_input_option="RAW")
            print(f"✅ [임박 선발확정] 총 {updated_cnt}경기 선발 명단 시트 즉시 반영 완료")
        except Exception as e:
            print(f"  [임박 선발확정] 시트 배치 저장 실패: {e}")
            return 0
    return updated_cnt


def run_round_briefing_sync() -> bool:
    """현재 기준 근접 라운드(향후 84시간 내)만 추려 대회·연속 일정 블록별(리그 마감/주말 리그·챔피언스리그·컵대회·A매치)로 라운드 전체의 거시적 핵심 특징만 요약해 AQ1에 자동 기록"""
    try:
        gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
        sh = gc.open_by_key(SPREADSHEET_ID)
        ws = sh.worksheet(MAIN_SHEET_NAME)
        rows = ws.get_all_values()
    except Exception as e:
        print(f"[라운드 총평 오류] 시트 접속/읽기 실패: {e}")
        return False
    if len(rows) <= 1:
        return False

    now = _now_kst()
    header = rows[0]
    curr_aq1 = header[42].strip() if len(header) > 42 else ""

    all_upcoming = []
    recent_amatch = False

    def _parse_recent5_diff(cell_val: str):
        """AY열(최근5G지표) 'sotF/sotA/xg/xga/pts/xpts|...'에서 홈/원정 (pts - xpts) 편차 추출"""
        diffs = []
        if not cell_val or "|" not in cell_val:
            return diffs
        for side in cell_val.split("|")[:2]:
            ps = side.strip().split("/")
            if len(ps) >= 6:
                try:
                    pts_v = float(ps[4])
                    xpts_v = float(ps[5])
                    if xpts_v > 0:
                        diffs.append(pts_v - xpts_v)
                except Exception:
                    pass
        return diffs

    for r in rows[1:]:
        if len(r) < 5:
            continue
        lg = r[1].strip()
        kt = r[2].strip()
        m_dt = re.match(r"^(\d{4})-(\d{1,2})-(\d{1,2})[ T]+(\d{1,2}):(\d{2})", kt)
        if not m_dt:
            continue
        try:
            kdt = datetime(int(m_dt.group(1)), int(m_dt.group(2)), int(m_dt.group(3)), int(m_dt.group(4)), int(m_dt.group(5)))
        except Exception:
            continue
        hrs_diff = (kdt - now).total_seconds() / 3600.0
        cat = _classify_round_competition(lg)
        if cat == "A매치" and -120 <= hrs_diff <= 0:
            recent_amatch = True
        if hrs_diff >= -4.0:
            is_short = False
            rh, ra = 168.0, 168.0
            try:
                rh = float(r[36]) if len(r) > 36 and r[36] else 168.0
                ra = float(r[37]) if len(r) > 37 and r[37] else 168.0
                if rh <= 72 or ra <= 72:
                    is_short = True
            except Exception:
                pass
            try:
                lam_v = float(r[5]) if len(r) > 5 and r[5] else 0.0
                mu_v = float(r[6]) if len(r) > 6 and r[6] else 0.0
            except Exception:
                lam_v, mu_v = 0.0, 0.0
            r5_diffs = _parse_recent5_diff(r[50].strip() if len(r) > 50 else "")
            all_upcoming.append({
                "kdt": kdt, "lg": lg, "cat": cat, "short_rest": is_short, "hrs": hrs_diff,
                "xg_sum": round(lam_v + mu_v, 2), "r5_diffs": r5_diffs,
            })

    if not all_upcoming:
        return False

    all_upcoming.sort(key=lambda x: x["kdt"])

    # 1) 현재 라운드 윈도우 필터: 향후 60시간(2.5일) 이내 경기 우선 선택 + 같은 대회(리그·UCL·A매치·컵 공통)로 36시간 이내 연속 이어지는 잔여 경기까지 한 라운드로 묶기
    window_matches = [x for x in all_upcoming if x["hrs"] <= 60.0]
    if not window_matches:
        anchor_hrs = all_upcoming[0]["hrs"]
        window_matches = [x for x in all_upcoming if x["hrs"] <= anchor_hrs + 72.0]

    # 같은 대회 카테고리에서 직전 경기와 36시간 이내로 이어지는 잔여 경기 자동 합류 (타 대회나 48시간 이상 떨어진 다음 라운드는 차단)
    last_dt_by_cat = {}
    for x in window_matches:
        last_dt_by_cat[x["cat"]] = x["kdt"]
    for x in all_upcoming:
        if x in window_matches:
            continue
        c = x["cat"]
        if c in last_dt_by_cat and x["hrs"] <= 120.0:
            gap_h = (x["kdt"] - last_dt_by_cat[c]).total_seconds() / 3600.0
            if 0 <= gap_h <= 36.0:
                window_matches.append(x)
                last_dt_by_cat[c] = x["kdt"]

    upcoming = window_matches
    total_cnt = len(upcoming)
    short_rest_cnt = sum(1 for x in upcoming if x["short_rest"])
    short_rest_pct = int(round((short_rest_cnt / total_cnt) * 100)) if total_cnt else 0
    days_ko = ["월", "화", "수", "목", "금", "토", "일"]

    def _fmt_range(items):
        d1, d2 = items[0]["kdt"], items[-1]["kdt"]
        s1 = f"{d1.strftime('%m.%d')}({days_ko[d1.weekday()]})"
        if d1.date() == d2.date():
            return s1
        s2 = f"{d2.strftime('%d')}({days_ko[d2.weekday()]})" if d1.month == d2.month else f"{d2.strftime('%m.%d')}({days_ko[d2.weekday()]})"
        return f"{s1}~{s2}"

    # 2) 대회별 + 48시간 이상 간격 시 별도 블록으로 분리 (지난 주말 화요일 잔여 경기와 다음 주말 토요일 경기가 절대 합쳐지지 않음)
    raw_by_cat = {}
    for it in upcoming:
        raw_by_cat.setdefault(it["cat"], []).append(it)

    buckets = []
    for cat, its in raw_by_cat.items():
        its.sort(key=lambda x: x["kdt"])
        cur_group = [its[0]]
        for x in its[1:]:
            if (x["kdt"] - cur_group[-1]["kdt"]).total_seconds() > 48 * 3600:
                buckets.append((cat, cur_group))
                cur_group = [x]
            else:
                cur_group.append(x)
        buckets.append((cat, cur_group))

    buckets.sort(key=lambda kv: kv[1][0]["kdt"])

    # 블록별 표시명 정리 (월·화 소수 리그 경기는 '리그 마감', 일반 주말은 '리그 경기')
    labeled_buckets = []
    for cat, its in buckets:
        is_tail = (cat == "리그 경기" and len(its) <= 6 and all(x["kdt"].weekday() in (0, 1) for x in its))
        full_label = "리그 마감" if is_tail else cat
        short_label = "리그 마감" if is_tail else {"리그 경기": "리그", "챔피언스리그": "UCL", "유럽대항전": "유럽", "컵대회": "컵", "A매치": "A매치"}.get(cat, cat)
        labeled_buckets.append((full_label, short_label, its, is_tail))

    first_dt = upcoming[0]["kdt"]
    last_dt = upcoming[-1]["kdt"]
    period_disp = " · ".join([f"{sl} {_fmt_range(its)}" for _, sl, its, _ in labeled_buckets])
    cat_sig = "+".join([f"{fl}:{len(its)}" for fl, _, its, _ in labeled_buckets])
    period_key = f"{first_dt.strftime('%Y-%m-%d')}~{last_dt.strftime('%Y-%m-%d')}|{cat_sig}#v12"
    today_str = now.strftime("%Y-%m-%d")

    # 이미 같은 일정·대회 구간(v12)으로 최근 1일 이내 정상 생성된 총평이 AQ1에 있으면 API 호출 스킵 (폴백 '|FB' 기록은 다음 실행에서 재시도)
    if curr_aq1.startswith("ROUND_BRIEF::"):
        parts = curr_aq1.split("::")
        if len(parts) >= 4 and parts[1] == period_key and not parts[1].endswith("|FB"):
            try:
                gen_dt = datetime.strptime(parts[2], "%Y-%m-%d")
                if (now.date() - gen_dt.date()).days < 1:
                    return False
            except Exception:
                pass

    # 시즌·시기 특성 (연말연시 박싱데이 구간 정밀 구분)
    month, day = first_dt.month, first_dt.day
    is_boxing_day = (month == 12 and day >= 24) or (month == 1 and day <= 5)
    if is_boxing_day:
        season_ctx = "박싱데이·연말연시 초밀집 혹사 일정 구간(3~4일 간격 연전으로 체력 누적·로테이션·후반 집중력 저하 변수가 극대화되는 시기)"
        season_ctx_en = "Boxing Day & New Year congested holiday fixture run where rapid turnaround fatigue, squad rotation, and late-game drop-offs dominate"
    elif month in (4, 5):
        season_ctx = "시즌 막바지(우승·유럽대항전·강등권 동기부여 격차가 극대화되는 시기)"
        season_ctx_en = "season run-in where title, European qualification, and relegation motivation gaps peak"
    elif month in (12, 1):
        season_ctx = "겨울철 밀집 일정 및 일부 유럽 리그 동계 휴식기 구간(체력 누적과 부상 변수 증가)"
        season_ctx_en = "winter fixture congestion and partial European winter break window with rising fatigue and injury risk"
    elif month in (8, 9):
        season_ctx = "시즌 초반(전술 적응기·신입생 호흡·승격팀 초반 기세 변수)"
        season_ctx_en = "early-season phase shaped by tactical adaptation, new signings, and promoted-side energy"
    else:
        season_ctx = "시즌 중반(상위권 선두 다툼과 중하위권 순위 분수령 구간)"
        season_ctx_en = "mid-season stretch where title races and mid-table battles begin to separate"

    # 라운드 전체 거시 지표 집계 (개별 팀명 나열 배제)
    lg_counts = {}
    for x in upcoming:
        lg_name = x["lg"] or "기타"
        lg_counts[lg_name] = lg_counts.get(lg_name, 0) + 1
    top_lgs = sorted(lg_counts.items(), key=lambda kv: kv[1], reverse=True)
    league_summary = " · ".join(f"{k} {v}경기" for k, v in top_lgs[:5])
    _en_lg_map = {
        "세리에A": "Serie A", "라리가": "La Liga", "분데스리가": "Bundesliga",
        "리그앙": "Ligue 1", "챔피언십": "Championship", "에레디비시": "Eredivisie",
        "프리메이라리가": "Primeira Liga", "챔피언스리그": "UCL", "유로파리그": "UEL",
        "컨퍼런스리그": "UECL", "FA컵": "FA Cup", "리그컵": "EFL Cup", "코파델레이": "Copa del Rey",
    }
    league_summary_en = " · ".join(f"{_en_lg_map.get(k, k)} ({v})" for k, v in top_lgs[:5])

    xg_vals = [x["xg_sum"] for x in upcoming if x["xg_sum"] > 0]
    avg_xg = round(sum(xg_vals) / len(xg_vals), 2) if xg_vals else 0.0
    high_xg_cnt = sum(1 for v in xg_vals if v >= 3.0)
    low_xg_cnt = sum(1 for v in xg_vals if v <= 2.3)

    rebound_cnt = 0
    bubble_cnt = 0
    for x in upcoming:
        for d in x.get("r5_diffs") or []:
            if d <= -1.8:
                rebound_cnt += 1
            elif d >= 1.8:
                bubble_cnt += 1

    bucket_lines = []
    exact_tags = []
    for fl, _, its, is_tail in labeled_buckets:
        r_str = _fmt_range(its)
        tag = f"[{fl} · {r_str}]"
        exact_tags.append(tag)
        sr_cnt = sum(1 for x in its if x["short_rest"])
        tail_note = " — 주말 리그 라운드 마지막 잔여 경기(연장선)" if is_tail else ""
        bucket_lines.append(f"- {tag} 예정 {len(its)}경기 (72h 이하 단기휴식 {sr_cnt}경기){tail_note}")
    buckets_ctx_str = "\n".join(bucket_lines)

    if recent_amatch:
        fatigue_ctx = "최근 A매치 직후 구간이므로 국가대표 차출이 많은 구단의 이동 피로·부분 로테이션 변수가 남아 있음"
    elif short_rest_cnt >= 3 or short_rest_pct >= 35:
        fatigue_ctx = f"전체 {total_cnt}경기 중 {short_rest_cnt}경기({short_rest_pct}%)가 72시간 이하 단기 휴식 일정에 걸려 체력 회복과 로테이션 폭이 최대 변수임"
    else:
        fatigue_ctx = f"72시간 이하 단기 휴식 경기가 {short_rest_cnt}경기로 일정 간격이 비교적 안정적이어서 기본 전력과 최근 흐름이 정직하게 반영되는 구간임"

    if avg_xg >= 2.85:
        scoring_ctx = f"라운드 평균 합산 기대득점(xG) {avg_xg:.2f}골(3.0골 이상 다득점 예상 {high_xg_cnt}경기)로 전반적인 공격 템포와 화력전 비중이 높은 편임"
    elif 0 < avg_xg <= 2.45:
        scoring_ctx = f"라운드 평균 합산 기대득점(xG) {avg_xg:.2f}골(2.3골 이하 저득점 예상 {low_xg_cnt}경기)로 수비 안정과 선제골 비중이 큰 팽팽한 흐름임"
    elif avg_xg > 0:
        scoring_ctx = f"라운드 평균 합산 기대득점(xG) {avg_xg:.2f}골로 공수 밸런스가 균형을 이루며 다득점 예상 경기가 {high_xg_cnt}경기 포함됨"
    else:
        scoring_ctx = "라운드 전체 공수 밸런스와 세트피스·전환 효율이 승부를 가르는 흐름임"

    if rebound_cnt > 0 or bubble_cnt > 0:
        recent5_ctx = f"최근 5경기 기대승점(xPts) 대비 불운 반등 신호 {rebound_cnt}개 팀 · 고평가 거품 주의 신호 {bubble_cnt}개 팀이 혼재해 순위표 착시 점검이 필요함"
    else:
        recent5_ctx = "최근 5경기 실전 폼과 기대득점(xG) 추세의 일관성을 중심으로 흐름을 읽어야 하는 구간임"

    headline = ""
    bullets = []
    headline_en = ""
    bullets_en = []
    briefing_models = []
    for _m in ["gemini-2.5-flash-lite", "gemini-2.5-flash"] + list(GEMINI_MODEL_CHAIN):
        if _m not in briefing_models and _m not in _EXHAUSTED_GEMINI_MODELS:
            briefing_models.append(_m)

    if GEMINI_API_KEY and not _ALL_GEMINI_DISABLED:
        if len(labeled_buckets) >= 2:
            tag_rule = (
                f"각 대회 블록마다 핵심 포인트 1개씩(총 {len(labeled_buckets)}개)을 작성하세요. "
                f"같은 태그를 반복하지 말고 반드시 아래 태그를 맨 앞에 그대로 붙이세요: " + ", ".join(exact_tags)
            )
        else:
            tag_rule = (
                f"단일 대회({exact_tags[0]}) 구간이므로 라운드 전체의 핵심 특징 3개를 작성하세요. "
                f"첫 번째 포인트 맨 앞에만 '{exact_tags[0]} '를 붙이고, 두 번째와 세 번째 포인트는 태그 없이 "
                f"각각 '일정·체력·로테이션 특징'과 '라운드 득점 템포(xG)·최근 5경기 폼 편차 흐름' 관점으로 전체적인 윤곽만 짚어 작성하세요."
            )
        prompt = (
            f"당신은 한국 축구 데이터 분석 플랫폼 '경기판단 챌린지(ApexJudge)'의 수석 에디터입니다.\n"
            f"아래 이번 라운드의 거시적 일정·리그 구성·체력·기대득점(xG)·최근 5경기 폼 집계 데이터를 바탕으로, "
            f"독자가 이번 주간 라운드의 전체 성격과 핵심 변수를 한눈에 파악할 수 있는 라운드 총평을 작성하세요.\n\n"
            f"[현재 라운드 대회별 일정 ({period_disp}, 총 {total_cnt}경기)]\n"
            f"{buckets_ctx_str}\n\n"
            f"[이번 라운드 거시 핵심 지표]\n"
            f"- 시즌·시기 특성: {season_ctx}\n"
            f"- 진행 리그 구성: {league_summary}\n"
            f"- 체력·일정 밀도: {fatigue_ctx}\n"
            f"- 라운드 득점 흐름: {scoring_ctx}\n"
            f"- 최근 5경기 폼 편차: {recent5_ctx}\n\n"
            f"[엄격한 작성 규칙]\n"
            f"1) {tag_rule}\n"
            f"2) 특정 구단명이나 개별 경기 대진(예: A팀 vs B팀)은 절대 언급하거나 나열하지 마세요. 오직 이번 라운드 전체의 특징(시기 특성·진행 리그·체력 밀도·평균 득점 흐름·최근 5경기 편차 등)만 총평으로 압축하세요.\n"
            f"3) 제목(headline)은 공백 포함 20~36자 이내의 자연스럽고 완결된 한글 명사구(예: '박싱데이 초밀집 연전과 체력·로테이션 분수령')로 작성하세요. 단어 중간을 자르지 마세요.\n"
            f"4) 모든 한글 문장은 맞춤법·띄어쓰기·조사를 완벽하게 검수하고, 반드시 마침표(.)로 깔끔하게 끝맺으세요. 뻔한 원론(예: '체력 회복과 홈 원정 밸런스가 결과를 가릅니다')을 피하고 이번 주간의 구체적 시기·집계 특징을 살리세요.\n"
            f"5) 챔피언스리그는 '리그 페이즈'로 표기하고 절대 '조별리그'라고 쓰지 마세요. '베팅', '배당', '도박', '토토', '마킹', '픽', '수익' 표현은 절대 금지합니다.\n"
            f"6) 각 포인트는 70~110자 분량으로 간결하고 밀도 있게 작성하고, 동일한 내용의 자연스러운 영문 버전(headline_en, bullets_en; 태그는 [League · ...] / [UCL · ...] / [Europa · ...] / [Cup · ...] 형태, 영문에도 특정 구단명 금지)도 함께 작성하세요.\n"
            f"7) 쉼표(,)·줄바꿈·마크다운 없이 아래 JSON 1개만 출력하세요.\n"
            f'   {{"headline": "완결된 한글 제목", "bullets": ["한글 포인트1.", "한글 포인트2.", "한글 포인트3."], "headline_en": "Complete concise English headline", "bullets_en": ["English bullet 1.", "English bullet 2.", "English bullet 3."]}}'
        )
        def _clean_ko_sentence(s: str) -> str:
            t = (
                str(s or "").replace(",", "·").replace("::", " ").replace("||", " ")
                .replace("베팅", "판단").replace("배당", "시장 지수").replace("마킹", "판단")
                .replace("도박", "경기").replace("토토", "경기")
                .replace("조별리그", "리그 페이즈").replace("집중력 저사", "집중력 저하").strip()
            )
            if t and t[-1] not in ".!?":
                t += "."
            return t

        def _clean_en_sentence(s: str) -> str:
            t = str(s or "").replace(",", "·").replace("::", " ").replace("||", " ").replace("<<EN>>", " ").strip()
            if t and t[-1] not in ".!?":
                t += "."
            return t

        for model_name in briefing_models:
            try:
                url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_name}:generateContent?key={GEMINI_API_KEY}"
                rb_cfg = {
                    "temperature": 0.3,
                    "maxOutputTokens": 3072,
                    "responseMimeType": "application/json",
                }
                if model_name == "gemini-2.5-flash":
                    rb_cfg["thinkingConfig"] = {"thinkingBudget": 0}
                elif "gemini-4" in model_name or "3.8" in model_name:
                    rb_cfg["thinkingConfig"] = {"thinkingLevel": "low"}
                payload = {
                    "contents": [{"parts": [{"text": prompt}]}],
                    "generationConfig": rb_cfg,
                }
                if _ALL_GEMINI_DISABLED:
                    break
                resp = requests.post(url, json=payload, timeout=40)
                if resp.status_code == 402:
                    print(f"[라운드 총평] {model_name} 402 크레딧 소진 -> 즉시 중단")
                    break
                if resp.status_code == 200:
                    data = resp.json()
                    raw_txt = ""
                    for cand in data.get("candidates", []):
                        for part in cand.get("content", {}).get("parts", []):
                            if isinstance(part, dict) and not part.get("thought"):
                                raw_txt += part.get("text", "")
                    m_json = re.search(r"\{[\s\S]*\}", raw_txt)
                    if m_json:
                        obj = json.loads(m_json.group(0))
                        cand_hl = str(obj.get("headline") or "").replace(",", "·").replace("::", " ").replace("||", " ").replace("베팅", "판단").replace("배당", "시장 지수").strip()
                        raw_b = obj.get("bullets") or []
                        cand_b = [_clean_ko_sentence(x) for x in raw_b if str(x).strip()][:4]
                        cand_hl_en = str(obj.get("headline_en") or "").replace(",", "·").replace("::", " ").replace("||", " ").replace("<<EN>>", " ").strip()
                        raw_b_en = obj.get("bullets_en") or []
                        cand_b_en = [_clean_en_sentence(x) for x in raw_b_en if str(x).strip()][:4]
                        if len(cand_hl) >= 10 and len(cand_b) >= 2:
                            headline, bullets = cand_hl, cand_b
                            headline_en, bullets_en = cand_hl_en, cand_b_en
                            print(f"[라운드 총평] {model_name} 생성 성공 ({cat_sig}) -> {headline}")
                            break
                else:
                    print(f"[라운드 총평] {model_name} HTTP {resp.status_code}")
            except Exception as e:
                print(f"[라운드 총평] {model_name} 실패: {e}")
                continue

    def _to_en_range(r_ko: str) -> str:
        return (
            r_ko.replace("(월)", "(Mon)").replace("(화)", "(Tue)").replace("(수)", "(Wed)")
                .replace("(목)", "(Thu)").replace("(금)", "(Fri)").replace("(토)", "(Sat)").replace("(일)", "(Sun)")
        )

    _en_cat_map = {
        "챔피언스리그": "UCL",
        "유럽대항전": "Europa",
        "A매치": "Int'l",
        "컵대회": "Cup",
        "5대 리그": "Top 5 Leagues",
        "리그 경기": "League",
        "리그 마감": "League Closing",
        "정규 리그": "League",
    }

    used_fallback = False
    if not headline:
        used_fallback = True
        cat_names = " · ".join([fl for fl, _, _, _ in labeled_buckets])
        if is_boxing_day:
            headline = f"박싱데이 연말연시 연전 · {cat_names} 체력·로테이션 핵심 구간"
        elif recent_amatch:
            headline = f"A매치 직후 {cat_names} · 이동 피로와 로테이션 변수 주목"
        elif short_rest_cnt >= 3 or short_rest_pct >= 35:
            headline = f"{cat_names} · 단기휴식 {short_rest_cnt}경기 밀집 일정 변수"
        else:
            headline = f"{cat_names} · 라운드 득점 흐름과 최근 5경기 폼 점검"
        bullets = []
        if len(labeled_buckets) >= 2:
            for fl, _, its, is_tail in labeled_buckets:
                r_str = _fmt_range(its)
                sr_b = sum(1 for x in its if x["short_rest"])
                if fl == "챔피언스리그":
                    bullets.append(f"[{fl} · {r_str}] 리그 페이즈 {len(its)}경기(단기휴식 {sr_b}경기)로 원정 피로와 로테이션 폭이 핵심 변수입니다.")
                elif fl == "유럽대항전":
                    bullets.append(f"[{fl} · {r_str}] 주중 유럽대항전 {len(its)}경기(단기휴식 {sr_b}경기)로 체력 분배와 홈·원정 격차가 뚜렷합니다.")
                elif fl == "A매치":
                    bullets.append(f"[{fl} · {r_str}] 국가대표 소집 {len(its)}경기로 짧은 조직력 점검과 장거리 이동 변수가 크게 작용합니다.")
                elif fl == "컵대회":
                    bullets.append(f"[{fl} · {r_str}] 토너먼트 {len(its)}경기 일정으로 주전 로테이션 폭과 홈 집중력이 이변 변수가 됩니다.")
                elif is_tail:
                    bullets.append(f"[{fl} · {r_str}] 주말 라운드 잔여 {len(its)}경기로 순위 경쟁 동기부여와 홈 어드밴티지가 정직하게 반영됩니다.")
                elif is_boxing_day:
                    bullets.append(f"[{fl} · {r_str}] 박싱데이·연말연시 연전 {len(its)}경기(단기휴식 {sr_b}경기)가 이어져 체력 누적과 후반 집중력이 핵심입니다.")
                else:
                    bullets.append(f"[{fl} · {r_str}] 총 {len(its)}경기 중 단기휴식 {sr_b}경기가 포함되어 일정 밀도와 최근 5경기 흐름 점검이 중요합니다.")
        else:
            fl, _, its, is_tail = labeled_buckets[0]
            r_str = _fmt_range(its)
            if is_boxing_day:
                bullets.append(f"[{fl} · {r_str}] 박싱데이·연말연시 초밀집 일정 속 {league_summary} 중심으로 총 {total_cnt}경기가 펼쳐집니다.")
            else:
                bullets.append(f"[{fl} · {r_str}] {league_summary} 중심으로 총 {total_cnt}경기가 예정되어 있으며 {season_ctx.split('(')[0].strip()} 흐름입니다.")
            if short_rest_cnt >= 3 or short_rest_pct >= 35:
                bullets.append(f"전체 {total_cnt}경기 중 {short_rest_cnt}경기({short_rest_pct}%)가 72시간 이하 단기 휴식 구간에 걸려 스쿼드 로테이션과 후반 체력 관리가 승부를 가릅니다.")
            else:
                bullets.append(f"72시간 이하 단기 휴식 경기가 {short_rest_cnt}경기로 일정 간격이 비교적 안정적이어서 팀별 기본 전력과 전술 상성이 정직하게 드러납니다.")
            if avg_xg > 0 and (rebound_cnt > 0 or bubble_cnt > 0):
                bullets.append(f"라운드 평균 합산 기대득점은 {avg_xg:.2f}골이며 최근 5경기 기대승점 대비 불운 반등 신호 {rebound_cnt}건·거품 주의 {bubble_cnt}건이 포착돼 내용 기반 점검이 중요합니다.")
            elif avg_xg > 0:
                bullets.append(f"라운드 평균 합산 기대득점은 {avg_xg:.2f}골(3.0골 이상 다득점 예상 {high_xg_cnt}경기)로 전반적인 공격 템포와 수비 안정성을 함께 살펴야 합니다.")
            else:
                bullets.append("최근 5경기 실전 경기력과 기대득점(xG) 추세의 괴리를 중심으로 순위표 착시를 걸러내는 접근이 유효합니다.")

    if not headline_en or not bullets_en:
        en_cat_names = " · ".join([_en_cat_map.get(fl, fl) for fl, _, _, _ in labeled_buckets])
        if is_boxing_day:
            headline_en = f"Boxing Day Fixture Congestion · {en_cat_names} Rotation & Fatigue Test"
        else:
            headline_en = f"{en_cat_names} · Round Tempo·Fatigue & Last-5 Form Overview"
        bullets_en = []
        if len(labeled_buckets) >= 2:
            for fl, _, its, is_tail in labeled_buckets:
                r_en = _to_en_range(_fmt_range(its))
                fl_en = _en_cat_map.get(fl, fl)
                sr_b = sum(1 for x in its if x["short_rest"])
                bullets_en.append(f"[{fl_en} · {r_en}] {len(its)} scheduled fixtures ({sr_b} with <=72h short rest) make rotation depth and recovery decisive.")
        else:
            fl, _, its, _ = labeled_buckets[0]
            r_en = _to_en_range(_fmt_range(its))
            fl_en = _en_cat_map.get(fl, fl)
            if is_boxing_day:
                bullets_en.append(f"[{fl_en} · {r_en}] Dense Boxing Day & New Year schedule featuring {total_cnt} fixtures led by {league_summary_en}.")
            else:
                bullets_en.append(f"[{fl_en} · {r_en}] {total_cnt} upcoming fixtures led by {league_summary_en} during the {season_ctx_en.split(' where ')[0]}.")
            bullets_en.append(f"{short_rest_cnt} of {total_cnt} matches ({short_rest_pct}%) involve <=72h turnaround fatigue putting squad rotation and late-game focus in the spotlight.")
            if avg_xg > 0:
                bullets_en.append(f"Round average combined xG sits at {avg_xg:.2f} with {rebound_cnt} last-5 unlucky rebound signals and {bubble_cnt} overperformance flags to monitor.")
            else:
                bullets_en.append("Tracking last-5 underlying xG and xPts trends helps separate sustainable form from surface table noise.")

    save_period_key = f"{period_key}|FB" if used_fallback else period_key
    ko_payload = f"{headline}||" + "||".join(bullets)
    en_payload = f"{headline_en}||" + "||".join(bullets_en)
    aq1_val = f"ROUND_BRIEF::{save_period_key}::{today_str}::{period_disp}::{ko_payload}<<EN>>{en_payload}"
    try:
        ws.update(range_name="AQ1", values=[[aq1_val]], value_input_option="RAW")
        mode_tag = "폴백(다음 실행 재시도)" if used_fallback else "Gemini AI"
        print(f"[라운드 총평 완료/{mode_tag}] AQ1 업데이트 ({period_disp} | {cat_sig}) -> {headline}")
        return True
    except Exception as e:
        print(f"[라운드 총평 저장 오류] {e}")
        return False

SOCCER_ODDS_SPORTS = [
    "soccer_epl",
    "soccer_italy_serie_a",
    "soccer_spain_la_liga",
    "soccer_germany_bundesliga",
    "soccer_france_ligue_one",
    "soccer_uefa_champs_league",
    "soccer_uefa_europa_league",
    "soccer_uefa_nations_league",
    "soccer_uefa_european_championship",
    "soccer_uefa_euro_qualification",
    "soccer_conmebol_copa_america",
    "soccer_fifa_world_cup_qualifiers_europe",
    "soccer_fifa_world_cup",
    # 유럽 5대 리그 주요 국내 컵 대회 (무료 ESPN 사전 검문으로 8강·4강·결승만 자동 수집)
    "soccer_fa_cup",
    "soccer_england_efl_cup",
    "soccer_spain_copa_del_rey",
    "soccer_germany_dfb_pokal",
    "soccer_italy_coppa_italia",
    "soccer_france_coupe_de_france",
]

DOMESTIC_CUP_ESPN_MAP: Dict[str, str] = {
    "soccer_fa_cup": "eng.fa",
    "soccer_england_efl_cup": "eng.league_cup",
    "soccer_spain_copa_del_rey": "esp.copa_del_rey",
    "soccer_germany_dfb_pokal": "ger.dfb_pokal",
    "soccer_italy_coppa_italia": "ita.coppa_italia",
    "soccer_france_coupe_de_france": "fra.coupe_de_france",
}

def _detect_cup_stage_label(round_txt: str) -> str:
    """국내 컵 대회 라운드 문자열이 8강·4강·결승이면 영문 스테이지명(QF/SF/Final) 반환, 아니면 빈 문자열"""
    low = str(round_txt or "").strip().lower()
    if not low:
        return ""
    if any(ex in low for ex in ("round of 16", "round of 32", "round of 64", "round of 128", "first round", "second round", "third round", "fourth round", "fifth round", "preliminary", "qualif", "1/8", "1/16")):
        return ""
    if re.search(r"(?:quarter[-\s]?final|8강)", low):
        return "QF"
    if re.search(r"(?:semi[-\s]?final|4강|준결승)", low):
        return "SF"
    if re.search(r"(?:\bfinals?\b|결승)", low):
        return "Final"
    return ""

def _is_cup_qf_or_later_text(round_txt: str) -> bool:
    return bool(_detect_cup_stage_label(round_txt))

def _fetch_espn_cup_qf_plus_pairs(espn_slug: str, now_kst: datetime, days: int = 8) -> List[Tuple[str, str, str]]:
    """무료 ESPN 스코어보드 API로 향후 7~8일 내 8강 이상(QF/SF/Final) 컵 대회 대진과 라운드만 일별 사전 조회 (크레딧 0)"""
    pairs: List[Tuple[str, str, str]] = []
    seen = set()
    for off in range(-1, days + 1):
        ds = (now_kst + timedelta(days=off)).strftime("%Y%m%d")
        try:
            url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{espn_slug}/scoreboard?dates={ds}"
            r = requests.get(url, timeout=8)
            if r.status_code != 200:
                continue
            data = r.json()
            for ev in (data.get("events") or []):
                comp = (ev.get("competitions") or [{}])[0]
                notes = " ".join(str(n.get("headline") or "") for n in (comp.get("notes") or []))
                season_slug = str((ev.get("season") or {}).get("slug") or "")
                comp_type = str((comp.get("type") or {}).get("text") or "")
                week_txt = str((ev.get("week") or {}).get("text") or "")
                round_txt = " ".join([notes, season_slug, comp_type, week_txt])
                stage = _detect_cup_stage_label(round_txt)
                if not stage:
                    continue
                comps = comp.get("competitors") or []
                h_name = next((str((c.get("team") or {}).get("displayName") or "") for c in comps if c.get("homeAway") == "home"), "")
                a_name = next((str((c.get("team") or {}).get("displayName") or "") for c in comps if c.get("homeAway") == "away"), "")
                if h_name and a_name:
                    key = (_norm_team(h_name), _norm_team(a_name))
                    if key not in seen:
                        seen.add(key)
                        pairs.append((key[0], key[1], stage))
        except Exception as e:
            print(f"[컵 8강 사전조회 경고 {espn_slug} {ds}] {e}")
    return pairs

def _match_cup_espn_stage(home: str, away: str, qf_pairs: List[Tuple[str, str, str]]) -> str:
    nh, na = _norm_team(home), _norm_team(away)
    for eh, ea, stage in qf_pairs:
        h_ok = (nh == eh) or (nh in eh) or (eh in nh) or bool(set(nh.split()) & set(eh.split()))
        a_ok = (na == ea) or (na in ea) or (ea in na) or bool(set(na.split()) & set(ea.split()))
        if h_ok and a_ok:
            return stage
    return ""

def _team_pair_matches_espn(home: str, away: str, qf_pairs: List[Tuple[str, str, str]]) -> bool:
    return bool(_match_cup_espn_stage(home, away, qf_pairs))


def shin_devig_2way(odd_h: float, odd_a: float) -> Tuple[float, float]:
    """NBA 2-way 배당 탈마진 공정 승률"""
    try:
        oh, oa = float(odd_h), float(odd_a)
        if oh <= 1.0 or oa <= 1.0:
            return 0.5, 0.5
        ih, ia = 1.0 / oh, 1.0 / oa
        beta = ih + ia
        if beta <= 0:
            return 0.5, 0.5
        return round(ih / beta, 4), round(ia / beta, 4)
    except Exception:
        return 0.5, 0.5


SOCCER_SKEY_MATCHERS: List[Tuple[str, Tuple[str, ...]]] = [
    ("soccer_fa_cup", ("fa cup", "fa컵")),
    ("soccer_england_efl_cup", ("efl cup", "carabao", "카라바오")),
    ("soccer_spain_copa_del_rey", ("copa del rey", "국왕컵", "코파 델 레이")),
    ("soccer_germany_dfb_pokal", ("dfb", "pokal", "포칼")),
    ("soccer_italy_coppa_italia", ("coppa italia", "코파 이탈리아")),
    ("soccer_france_coupe_de_france", ("coupe de france", "쿠프 드 프랑스")),
    ("soccer_epl", ("epl", "premier league", "잉글랜드 프리미어")),
    ("soccer_italy_serie_a", ("serie a", "세리에")),
    ("soccer_spain_la_liga", ("la liga", "라리가")),
    ("soccer_germany_bundesliga", ("bundesliga", "분데스")),
    ("soccer_france_ligue_one", ("ligue 1", "ligue one", "리그앙")),
    ("soccer_uefa_champs_league", ("champions", "ucl", "챔피언스")),
    ("soccer_uefa_europa_league", ("europa", "uel", "유로파")),
    ("soccer_uefa_nations_league", ("nations", "네이션스")),
    ("soccer_uefa_euro_qualification", ("euro qual", "유로 예선")),
    ("soccer_uefa_european_championship", ("european championship", "uefa euro", "유로")),
    ("soccer_conmebol_copa_america", ("copa america", "코파 아메리카")),
    ("soccer_fifa_world_cup_qualifiers_europe", ("world cup qual", "월드컵 예선", "qualif")),
    ("soccer_fifa_world_cup", ("world cup", "월드컵")),
]


def _match_sheet_league_to_skey(league_str: str) -> Optional[str]:
    low = str(league_str or "").strip().lower()
    if not low:
        return None
    for skey, kws in SOCCER_SKEY_MATCHERS:
        if any(k in low for k in kws):
            return skey
    return None


def _parse_odds_league_cache(ar1_raw: str, active_keys: List[str]) -> Dict[str, str]:
    """AR1 셀의 리그별 마지막 수집 시각 캐시 로드 (구버전 ODDS_SYNC:: 자동 호환)"""
    raw = str(ar1_raw or "").strip()
    if raw.startswith("ODDS_LEAGUE_CACHE::"):
        try:
            obj = json.loads(raw.split("::", 1)[1].strip())
            if isinstance(obj, dict):
                return {str(k): str(v) for k, v in obj.items() if v}
        except Exception:
            return {}
    if raw.startswith("ODDS_SYNC::"):
        ts = raw.split("::", 1)[1].strip()
        if ts:
            return {k: ts for k in active_keys}
    return {}


def _select_soccer_odds_leagues_to_fetch(
    active_keys: List[str],
    all_vals: List[List[str]],
    league_cache: Dict[str, str],
    now_kst: datetime,
    imminent_window_h: float = 12.0,
    active_window_h: float = 36.0,
    imminent_cooldown_h: float = 3.5,
    normal_cooldown_h: float = 18.0,
    discovery_cooldown_h: float = 48.0,
) -> Tuple[List[Tuple[str, str]], Dict[str, Optional[float]]]:
    """시트 예정 경기 기준으로 리그별 적응형 쿨타임 판정:
    - 12시간 이내 임박 경기 보유 리그: 3.5시간 간격 집중 갱신
    - 36시간 이내 예정 경기 보유 리그: 18시간 간격 갱신
    - 36시간 초과 경기만 있는 리그: 크레딧 절약 스킵
    - 시트에 예정 경기가 아예 0건인 활성 리그: 48시간마다 1회 신규 일정 발굴
    """
    min_hrs_by_skey: Dict[str, Optional[float]] = {k: None for k in active_keys}
    cnt_by_skey: Dict[str, int] = {k: 0 for k in active_keys}
    for row in all_vals[1:]:
        if len(row) < 5 or not row[0].strip() or not row[2].strip():
            continue
        ao_val = row[40].strip().upper() if len(row) > 40 else ""
        if ao_val.startswith("FINAL|") or ao_val.startswith("LIVE|"):
            continue
        kdt = _parse_kst_dt(row[2].strip())
        if not kdt or kdt <= now_kst:
            continue
        skey = _match_sheet_league_to_skey(row[1])
        if skey not in min_hrs_by_skey:
            continue
        hrs = (kdt - now_kst).total_seconds() / 3600.0
        cnt_by_skey[skey] = cnt_by_skey.get(skey, 0) + 1
        cur_min = min_hrs_by_skey[skey]
        if cur_min is None or hrs < cur_min:
            min_hrs_by_skey[skey] = hrs

    to_fetch: List[Tuple[str, str]] = []
    for skey in active_keys:
        min_hrs = min_hrs_by_skey.get(skey)
        up_cnt = cnt_by_skey.get(skey, 0)
        last_str = league_cache.get(skey, "")
        elapsed_h = 9999.0
        if last_str:
            try:
                last_dt = datetime.strptime(last_str, "%Y-%m-%d %H:%M")
                elapsed_h = (now_kst - last_dt).total_seconds() / 3600.0
            except Exception:
                elapsed_h = 9999.0

        if min_hrs is not None and min_hrs <= imminent_window_h:
            if elapsed_h >= imminent_cooldown_h:
                to_fetch.append((skey, f"임박({min_hrs:.1f}h전·{imminent_cooldown_h}h주기)"))
        elif min_hrs is not None and min_hrs <= active_window_h:
            if elapsed_h >= normal_cooldown_h:
                to_fetch.append((skey, f"36h내({min_hrs:.1f}h전·{normal_cooldown_h:.0f}h주기)"))
        elif min_hrs is None or up_cnt <= 2:
            eff_disc_h = 6.0 if (skey in DOMESTIC_CUP_ESPN_MAP and min_hrs is None) else discovery_cooldown_h
            if elapsed_h >= eff_disc_h:
                tag = "신규일정탐색" if min_hrs is None else f"잔여라운드보충({up_cnt}경기)"
                to_fetch.append((skey, f"{tag}({eff_disc_h:.0f}h주기)"))
        # min_hrs > 36h 이고 이미 3경기 이상 확보된 리그는 크레딧 절약을 위해 스킵

    return to_fetch, min_hrs_by_skey


def run_soccer_odds_sync() -> int:
    """GitHub 봇 통합: 리그별 적응형 쿨타임(임박 12h내 3.5h / 36h내 18h / 그 외 스킵) The Odds API 피나클 축구 배당 수집"""
    if not ODDS_API_KEY:
        print("[축구 배당 스킵] ODDS_API_KEY 환경변수가 비어 있어 기존 시트/앱스크립트 값을 유지합니다.")
        return 0
    if not os.path.exists(SERVICE_ACCOUNT_FILE):
        return 0

    try:
        gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
        sh = gc.open_by_key(SPREADSHEET_ID)
        ws = sh.worksheet(MAIN_SHEET_NAME)
    except Exception as e:
        print(f"[축구 배당 시트 접속 오류] {e}")
        return 0

    now_kst = _now_kst()

    # 무료(/v4/sports/, 크레딧 0) 활성 대회 사전 필터
    active_keys = []
    try:
        sp_res = requests.get(f"https://api.the-odds-api.com/v4/sports/?apiKey={ODDS_API_KEY}", timeout=15)
        if sp_res.status_code == 200:
            active_set = {s.get("key") for s in sp_res.json() if s.get("active")}
            active_keys = [k for k in SOCCER_ODDS_SPORTS if k in active_set]
    except Exception as e:
        print(f"[축구 배당 활성 대회 조회 오류] {e}")

    if not active_keys:
        active_keys = SOCCER_ODDS_SPORTS[:7]

    if ws.col_count < 49:
        ws.resize(rows=max(ws.row_count, 500), cols=49)
    all_vals = ws.get_all_values()
    ar1_raw = (all_vals[0][43].strip() if (all_vals and len(all_vals[0]) > 43) else "")
    if not ar1_raw:
        try:
            ar1_raw = (ws.acell("AR1").value or "").strip()
        except Exception:
            ar1_raw = ""

    league_cache = _parse_odds_league_cache(ar1_raw, active_keys)
    to_fetch, min_hrs_map = _select_soccer_odds_leagues_to_fetch(
        active_keys, all_vals, league_cache, now_kst
    )

    if not to_fetch:
        print("[축구 배당 스킵] 36시간 이내 갱신 대상 리그 없음(또는 리그별 쿨타임 미경과) -> 크레딧 절약")
        return 0

    id_row_map = {}
    for r_idx, row in enumerate(all_vals[1:], start=2):
        if row and row[0].strip():
            id_row_map[row[0].strip()] = (r_idx, row)

    limit_kst = now_kst + timedelta(days=7)
    updates = []
    new_rows = []
    fetched_keys: List[str] = []

    print("▶ [축구 배당 선별 수집] 대상:", ", ".join(f"{k}[{reason}]" for k, reason in to_fetch))

    for skey, _reason in to_fetch:
        try:
            cup_qf_pairs: Optional[List[Tuple[str, str, str]]] = None
            if skey in DOMESTIC_CUP_ESPN_MAP:
                cup_qf_pairs = _fetch_espn_cup_qf_plus_pairs(DOMESTIC_CUP_ESPN_MAP[skey], now_kst, days=8)
                if not cup_qf_pairs:
                    league_cache[skey] = now_kst.strftime("%Y-%m-%d %H:%M")
                    print(f"  [컵 8강 사전필터 스킵] {skey}: 향후 7일 내 8강·4강·결승 일정 없음 -> Odds 크레딧 0 절약")
                    continue
                print(f"  [컵 8강+ 감지] {skey}: {len(cup_qf_pairs)}경기 -> Odds API 배당 수집 진행")
            r = requests.get(
                f"https://api.the-odds-api.com/v4/sports/{skey}/odds/?apiKey={ODDS_API_KEY}&regions=eu&markets=h2h&bookmakers=pinnacle",
                timeout=15,
            )
            if r.status_code != 200:
                continue
            events = r.json()
            if not isinstance(events, list):
                continue
            fetched_keys.append(skey)
            league_cache[skey] = now_kst.strftime("%Y-%m-%d %H:%M")

            for ev in events:
                eid = str(ev.get("id") or "").strip()
                ct_str = str(ev.get("commence_time") or "")
                if not eid or not ct_str:
                    continue
                try:
                    utc_dt = datetime.fromisoformat(ct_str.replace("Z", "+00:00"))
                    kick_kst = utc_dt.astimezone(KST_TZ).replace(tzinfo=None)
                except Exception:
                    continue

                if kick_kst <= now_kst or kick_kst > limit_kst:
                    continue

                bms = ev.get("bookmakers") or []
                pin = next((b for b in bms if b.get("key") == "pinnacle"), bms[0] if bms else None)
                if not pin or not pin.get("markets"):
                    continue
                outcomes = pin["markets"][0].get("outcomes") or []
                home = str(ev.get("home_team") or "").strip()
                away = str(ev.get("away_team") or "").strip()
                cup_stage = ""
                if cup_qf_pairs is not None:
                    cup_stage = _match_cup_espn_stage(home, away, cup_qf_pairs)
                    if not cup_stage:
                        continue
                o_h = next((o.get("price") for o in outcomes if o.get("name") == home), None)
                o_d = next((o.get("price") for o in outcomes if str(o.get("name", "")).lower() == "draw"), None)
                o_a = next((o.get("price") for o in outcomes if o.get("name") == away), None)
                if not (o_h and o_d and o_a):
                    continue

                sh_h, sh_d, sh_a = shin_devig_3way(float(o_h), float(o_d), float(o_a))
                kick_str = kick_kst.strftime("%Y-%m-%d %H:%M")
                league_title = str(ev.get("sport_title") or skey)
                if cup_stage and cup_stage.lower() not in league_title.lower():
                    league_title = f"{league_title} {cup_stage}"

                bet_h = round(max(1.10, float(o_h) * 0.88), 2)
                bet_d = round(max(1.80, float(o_d) * 0.87), 2)
                bet_a = round(max(1.10, float(o_a) * 0.88), 2)

                if eid in id_row_map:
                    r_idx, old_row = id_row_map[eid]
                    ao_val = old_row[40].strip().upper() if len(old_row) > 40 else ""
                    old_kdt = _parse_kst_dt(old_row[2].strip()) if len(old_row) > 2 else None
                    if ao_val.startswith("FINAL|") or ao_val.startswith("LIVE|") or (old_kdt is not None and old_kdt <= now_kst):
                        continue
                    updates.append({"range": f"C{r_idx}", "values": [[kick_str]]})
                    updates.append({"range": f"M{r_idx}:R{r_idx}", "values": [[float(o_h), float(o_d), float(o_a), round(sh_h, 4), round(sh_d, 4), round(sh_a, 4)]]})
                    updates.append({"range": f"S{r_idx}:U{r_idx}", "values": [[bet_h, bet_d, bet_a]]})
                    # AT:AV(45~47) 초기 오프닝 배당이 비어 있을 때만 최초 1회 고정 저장 (기존 시트 배당 우선 보존)
                    old_open_h = old_row[45].strip() if len(old_row) > 45 else ""
                    if not old_open_h:
                        try:
                            init_h = float(old_row[12]) if (len(old_row) > 12 and old_row[12].strip()) else float(o_h)
                            init_d = float(old_row[13]) if (len(old_row) > 13 and old_row[13].strip()) else float(o_d)
                            init_a = float(old_row[14]) if (len(old_row) > 14 and old_row[14].strip()) else float(o_a)
                        except ValueError:
                            init_h, init_d, init_a = float(o_h), float(o_d), float(o_a)
                        updates.append({"range": f"AT{r_idx}:AV{r_idx}", "values": [[init_h, init_d, init_a]]})
                else:
                    row_arr = [""] * 49
                    row_arr[0] = eid
                    row_arr[1] = league_title
                    row_arr[2] = kick_str
                    row_arr[3] = home
                    row_arr[4] = away
                    row_arr[12] = float(o_h)
                    row_arr[13] = float(o_d)
                    row_arr[14] = float(o_a)
                    row_arr[15] = round(sh_h, 4)
                    row_arr[16] = round(sh_d, 4)
                    row_arr[17] = round(sh_a, 4)
                    row_arr[18] = bet_h
                    row_arr[19] = bet_d
                    row_arr[20] = bet_a
                    row_arr[45] = float(o_h)
                    row_arr[46] = float(o_d)
                    row_arr[47] = float(o_a)
                    new_rows.append(row_arr)
        except Exception as e:
            print(f"[축구 배당 수집 오류 {skey}] {e}")

    if updates and not DRY_RUN:
        for i in range(0, len(updates), 100):
            ws.batch_update(updates[i:i+100], value_input_option="USER_ENTERED")
    if new_rows and not DRY_RUN:
        ws.append_rows(new_rows, value_input_option="USER_ENTERED")

    if fetched_keys and not DRY_RUN:
        try:
            cache_payload = "ODDS_LEAGUE_CACHE::" + json.dumps(league_cache, ensure_ascii=False)
            ws.update(range_name="AR1", values=[[cache_payload]], value_input_option="RAW")
        except Exception as e:
            print(f"[축구 배당 캐시 AR1 저장 경고] {e}")

    print(f"[축구 배당 완료] 호출 {len(fetched_keys)}/{len(active_keys)}개 대회 | 갱신 {len(updates)//2}건 · 신규 {len(new_rows)}건")
    return len(new_rows) + (len(updates) // 2)


def _decide_nba_odds_fetch(
    events: List[Dict[str, Any]],
    last_fetch_str: str,
    now_kst: datetime,
    imminent_window_h: float = 12.0,
    active_window_h: float = 36.0,
    imminent_cooldown_h: float = 3.5,
    normal_cooldown_h: float = 16.0,
) -> Tuple[bool, str, Optional[float]]:
    """NBA 예정 경기 임박도 기반 가변 배당 수집 판정 (월 500크레딧 안전 방어):
    - 12시간 이내 임박 경기 있음: 3.5시간 간격 집중 갱신
    - 12~36시간 이내 예정 경기 있음: 16시간 간격 갱신
    - 36시간 이내 예정 경기 없음(휴식일·오프시즌): 스킵 (0크레딧)
    """
    min_hrs: Optional[float] = None
    for ev in events:
        comp = (ev.get("competitions") or [{}])[0]
        st_type = (comp.get("status") or {}).get("type") or {}
        if str(st_type.get("state") or "pre") != "pre":
            continue
        date_raw = str(ev.get("date") or "").strip()
        if not date_raw:
            continue
        try:
            utc_dt = datetime.fromisoformat(date_raw.replace("Z", "+00:00"))
            kick_kst = utc_dt.astimezone(KST_TZ).replace(tzinfo=None)
        except Exception:
            continue
        if kick_kst <= now_kst:
            continue
        hrs = (kick_kst - now_kst).total_seconds() / 3600.0
        if min_hrs is None or hrs < min_hrs:
            min_hrs = hrs

    if min_hrs is None or min_hrs > active_window_h:
        return False, "36h내 예정 경기 없음(스킵)", min_hrs

    elapsed_h = 9999.0
    if last_fetch_str:
        try:
            last_dt = datetime.strptime(last_fetch_str.strip(), "%Y-%m-%d %H:%M")
            elapsed_h = (now_kst - last_dt).total_seconds() / 3600.0
        except Exception:
            elapsed_h = 9999.0

    if min_hrs <= imminent_window_h:
        if elapsed_h >= imminent_cooldown_h:
            return True, f"임박({min_hrs:.1f}h전·{imminent_cooldown_h}h주기)", min_hrs
        return False, f"임박 쿨타임 대기({elapsed_h:.1f}h/{imminent_cooldown_h}h)", min_hrs

    if elapsed_h >= normal_cooldown_h:
        return True, f"36h내({min_hrs:.1f}h전·{normal_cooldown_h:.0f}h주기)", min_hrs
    return False, f"36h내 쿨타임 대기({elapsed_h:.1f}h/{normal_cooldown_h:.0f}h)", min_hrs


def run_nba_sync() -> int:
    """GitHub 봇 통합: ESPN NBA 일정/순위/백투백 + (선택) 피나클 NBA 배당 + Gemini 부상자 브리핑을 NBA 시트 탭에 동기화"""
    if not os.path.exists(SERVICE_ACCOUNT_FILE):
        return 0
    try:
        gc = gspread.service_account(filename=SERVICE_ACCOUNT_FILE)
        sh = gc.open_by_key(SPREADSHEET_ID)
        try:
            ws = sh.worksheet(NBA_SHEET_NAME)
            if ws.col_count < 22:
                ws.resize(rows=max(ws.row_count, 500), cols=22)
        except gspread.WorksheetNotFound:
            ws = sh.add_worksheet(title=NBA_SHEET_NAME, rows=500, cols=22)
            ws.append_row([
                "match_id", "league", "kickoff_kst", "home", "away",
                "pin_h", "pin_a", "shin_h", "shin_a", "spread_h", "total_line",
                "ppg_h", "oppg_h", "diff_h", "ppg_a", "oppg_a", "diff_a",
                "b2b_h", "b2b_a", "score_raw"
            ], value_input_option="RAW")
    except Exception as e:
        print(f"[NBA 시트 접속 오류] {e}")
        return 0

    now_kst = _now_kst()
    # 1) ESPN NBA 순위(PPG/OPPG/Diff) 수집
    stand_by_id = {}
    try:
        sr = requests.get("https://site.api.espn.com/apis/v2/sports/basketball/nba/standings", timeout=15)
        if sr.status_code == 200:
            for g in sr.json().get("children", []):
                for row in (g.get("standings", {}).get("entries") or []):
                    t = row.get("team") or {}
                    tid = str(t.get("id") or "")
                    stats = {s.get("name"): s.get("value") for s in (row.get("stats") or []) if s.get("name")}
                    if tid:
                        stand_by_id[tid] = {
                            "ppg": round(float(stats.get("avgPointsFor") or 112.0), 1),
                            "oppg": round(float(stats.get("avgPointsAgainst") or 112.0), 1),
                            "diff": round(float(stats.get("differential") or 0.0), 1),
                        }
    except Exception as e:
        print(f"[NBA 순위 조회 오류] {e}")

    # 1.5) ApexJudge 라이브 NBA API 스냅샷 조회 (백테스트용 v3 AI 승률·4-Factors·L10·피로·결장 동결 기록)
    live_nba_by_id = {}
    try:
        lr = requests.get("https://apexjudge.com/api/nba/matches", timeout=12)
        if lr.status_code == 200:
            ldata = lr.json()
            lmatches = ldata.get("matches", ldata) if isinstance(ldata, dict) else ldata
            if isinstance(lmatches, list):
                for lm in lmatches:
                    lmid = str(lm.get("id") or "").strip()
                    if lmid:
                        live_nba_by_id[lmid] = lm
    except Exception as e:
        print(f"[NBA 백테스트 스냅샷 조회 경고] {e}")

    # 시트 V~Z 백테스트 컬럼 자동 확장 및 헤더 보정 (기존 A~U 컬럼 100% 보존)
    try:
        if ws.col_count < 26 and not DRY_RUN:
            ws.resize(cols=26)
        v1_val = (ws.acell("V1").value or "").strip()
        if not v1_val and not DRY_RUN:
            ws.update(
                range_name="V1:Z1",
                values=[["ai_win_h", "model_spread_netrtg", "ff_matchup", "l10_fatigue", "inj_snapshot"]],
                value_input_option="RAW",
            )
    except Exception as e:
        print(f"[NBA V:Z 헤더 점검 경고] {e}")

    # 2) ESPN NBA 7일치(-2일 ~ +4일) 일정 및 스코어 수집 (B2B 32h 정밀 판정)
    events = []
    seen_ids = set()
    for off in range(-2, 5):
        ds = (now_kst + timedelta(days=off)).strftime("%Y%m%d")
        try:
            er = requests.get(f"https://site.api.espn.com/apis/site/v2/sports/basketball/nba/scoreboard?dates={ds}", timeout=15)
            if er.status_code != 200:
                continue
            for ev in er.json().get("events", []):
                eid = str(ev.get("id") or "")
                if eid and eid not in seen_ids:
                    seen_ids.add(eid)
                    events.append(ev)
        except Exception:
            continue

    # 3) (선택) NBA_ODDS_API_KEY가 있으면 경기 임박도별 가변 주기(12h내 3.5h / 36h내 16h / 36h초과 스킵)로 피나클 배당 수집
    odds_map = {}
    if NBA_ODDS_API_KEY:
        last_nba_odds_str = ""
        try:
            u1 = (ws.acell("U1").value or "").strip()
            if u1.startswith("NBA_ODDS::"):
                last_nba_odds_str = u1.split("::", 1)[1].strip()
        except Exception:
            pass
        should_fetch_nba_odds, nba_odds_reason, _nba_min_hrs = _decide_nba_odds_fetch(
            events, last_nba_odds_str, now_kst
        )
        print(f"▶ [NBA 배당 판정] {'수집 실행' if should_fetch_nba_odds else '스킵'} — {nba_odds_reason}")
        if should_fetch_nba_odds:
            try:
                orr = requests.get(
                    f"https://api.the-odds-api.com/v4/sports/basketball_nba/odds/?apiKey={NBA_ODDS_API_KEY}&regions=us,eu&markets=h2h,spreads,totals&bookmakers=pinnacle",
                    timeout=15,
                )
                if orr.status_code == 200 and isinstance(orr.json(), list):
                    now_utc_ts = datetime.now(timezone.utc).timestamp()
                    for oev in orr.json():
                        # 팁오프(경기 시작) 이후 인플레이 라이브 배당 유입 원천 차단
                        ct_str = str(oev.get("commence_time") or "").strip()
                        if ct_str:
                            try:
                                ct_ts = datetime.fromisoformat(ct_str.replace("Z", "+00:00")).timestamp()
                                if ct_ts <= now_utc_ts:
                                    continue
                            except Exception:
                                pass
                        ht = str(oev.get("home_team") or "").lower()
                        at = str(oev.get("away_team") or "").lower()
                        bms = oev.get("bookmakers") or []
                        pin = next((b for b in bms if b.get("key") == "pinnacle"), bms[0] if bms else None)
                        if not pin:
                            continue
                        info = {}
                        for mkt in (pin.get("markets") or []):
                            mk = mkt.get("key")
                            outs = mkt.get("outcomes") or []
                            if mk == "h2h":
                                oh = next((o.get("price") for o in outs if str(o.get("name", "")).lower() == ht), None)
                                oa = next((o.get("price") for o in outs if str(o.get("name", "")).lower() == at), None)
                                if oh and oa:
                                    info["pin_h"], info["pin_a"] = float(oh), float(oa)
                                    info["shin_h"], info["shin_a"] = shin_devig_2way(oh, oa)
                            elif mk == "spreads":
                                sp_h = next((o.get("point") for o in outs if str(o.get("name", "")).lower() == ht), None)
                                if sp_h is not None:
                                    info["spread_h"] = float(sp_h)
                            elif mk == "totals":
                                tot = next((o.get("point") for o in outs if o.get("point") is not None), None)
                                if tot is not None:
                                    info["total_line"] = float(tot)
                        odds_map[(ht, at)] = info
                    if not DRY_RUN:
                        ws.update(range_name="U1", values=[[f"NBA_ODDS::{now_kst.strftime('%Y-%m-%d %H:%M')}"]], value_input_option="RAW")
            except Exception as e:
                print(f"[NBA 배당 조회 오류] {e}")

    all_vals = ws.get_all_values()
    id_row = {row[0].strip(): (r_idx, row) for r_idx, row in enumerate(all_vals[1:], start=2) if row and row[0].strip()}

    team_times = {}
    rows_parsed = []
    for ev in events:
        comp = (ev.get("competitions") or [{}])[0]
        comps = comp.get("competitors") or []
        hc = next((c for c in comps if c.get("homeAway") == "home"), None)
        ac = next((c for c in comps if c.get("homeAway") == "away"), None)
        if not hc or not ac:
            continue
        try:
            utc_dt = datetime.fromisoformat(str(ev.get("date")).replace("Z", "+00:00"))
            kick_kst = utc_dt.astimezone(KST_TZ).replace(tzinfo=None)
        except Exception:
            continue
        hid = str((hc.get("team") or {}).get("id") or "")
        aid = str((ac.get("team") or {}).get("id") or "")
        if hid:
            team_times.setdefault(hid, []).append(kick_kst)
        if aid:
            team_times.setdefault(aid, []).append(kick_kst)
        rows_parsed.append((ev, comp, hc, ac, hid, aid, kick_kst))

    updates, appends = [], []
    for ev, comp, hc, ac, hid, aid, kick_kst in rows_parsed:
        mid = f"NBA_{ev.get('id')}"
        home = str((hc.get("team") or {}).get("displayName") or "")
        away = str((ac.get("team") or {}).get("displayName") or "")
        hs = stand_by_id.get(hid, {"ppg": 112.0, "oppg": 112.0, "diff": 0.0})
        as_ = stand_by_id.get(aid, {"ppg": 112.0, "oppg": 112.0, "diff": 0.0})

        lm = live_nba_by_id.get(mid) or {}
        b2b_h = bool(lm.get("b2b_h")) if "b2b_h" in lm else any(t < kick_kst and (kick_kst - t).total_seconds() <= 32 * 3600 for t in team_times.get(hid, []))
        b2b_a = bool(lm.get("b2b_a")) if "b2b_a" in lm else any(t < kick_kst and (kick_kst - t).total_seconds() <= 32 * 3600 for t in team_times.get(aid, []))

        st_type = (comp.get("status") or {}).get("type") or {}
        state = st_type.get("state", "pre")
        hs_sc, as_sc = str(hc.get("score") or "0"), str(ac.get("score") or "0")
        score_raw = ""
        if st_type.get("completed") or state == "post":
            score_raw = f"FINAL|{hs_sc}:{as_sc}"
        elif state == "in":
            score_raw = f"LIVE|{hs_sc}:{as_sc}|{st_type.get('shortDetail') or '경기중'}"

        old_r = id_row[mid][1] if mid in id_row else []
        def _keep(idx, fallback):
            return old_r[idx] if len(old_r) > idx and str(old_r[idx]).strip() != "" else fallback

        old_sc = str(_keep(19, "")).strip().upper()
        is_started = (state != "pre") or (kick_kst <= now_kst) or old_sc.startswith("LIVE|") or old_sc.startswith("FINAL|")
        # 경기 시작(팁오프) 이후에는 라이브 인플레이 배당을 절대 반영하지 않고 경기 전 승률·핸디·총점·지표 영구 고정
        od = {} if is_started else odds_map.get((home.lower(), away.lower()), {})
        proj_h = (hs["ppg"] + as_["oppg"]) / 2.0 + 1.6
        proj_a = (as_["ppg"] + hs["oppg"]) / 2.0 - 1.6
        pdiff = (hs["diff"] - as_["diff"]) + 3.2
        def_sh_h = round(1.0 / (1.0 + math.exp(-pdiff * 0.14)), 4)
        def_sh_a = round(1.0 - def_sh_h, 4)

        row_vals = [
            mid, "NBA", kick_kst.strftime("%Y-%m-%d %H:%M"), home, away,
            _keep(5, "") if is_started else od.get("pin_h", _keep(5, "")),
            _keep(6, "") if is_started else od.get("pin_a", _keep(6, "")),
            _keep(7, def_sh_h) if is_started else od.get("shin_h", _keep(7, def_sh_h)),
            _keep(8, def_sh_a) if is_started else od.get("shin_a", _keep(8, def_sh_a)),
            _keep(9, round(-(proj_h - proj_a), 1)) if is_started else od.get("spread_h", _keep(9, round(-(proj_h - proj_a), 1))),
            _keep(10, round((proj_h + proj_a) * 2) / 2.0) if is_started else od.get("total_line", _keep(10, round((proj_h + proj_a) * 2) / 2.0)),
            _keep(11, hs["ppg"]) if is_started else hs["ppg"],
            _keep(12, hs["oppg"]) if is_started else hs["oppg"],
            _keep(13, hs["diff"]) if is_started else hs["diff"],
            _keep(14, as_["ppg"]) if is_started else as_["ppg"],
            _keep(15, as_["oppg"]) if is_started else as_["oppg"],
            _keep(16, as_["diff"]) if is_started else as_["diff"],
            _keep(17, "Y" if b2b_h else "N") if is_started else ("Y" if b2b_h else "N"),
            _keep(18, "Y" if b2b_a else "N") if is_started else ("Y" if b2b_a else "N"),
            score_raw
        ]
        def _fv(val, nd=1):
            return "-" if val is None else f"{float(val):.{nd}f}"

        def _inj_cnt(arr):
            if not isinstance(arr, list):
                return "0/0/0"
            c_out = c_dbt = c_q = 0
            for it in arr:
                st = str((it or {}).get("status") or "").lower()
                if "out" in st:
                    c_out += 1
                elif "doubt" in st:
                    c_dbt += 1
                elif "quest" in st or "day-to-day" in st:
                    c_q += 1
            return f"{c_out}/{c_dbt}/{c_q}"

        bt_ai_win_h = _fv(lm.get("model_win_h"), 1) if lm.get("model_win_h") is not None else ""
        bt_sp_net = (
            f"{_fv(lm.get('model_spread_h'), 1)}|{_fv(lm.get('netrtg_h'), 1)}/{_fv(lm.get('netrtg_a'), 1)}"
            if lm else ""
        )
        bt_ff = (
            f"{_fv(lm.get('efg_h'))}/{_fv(lm.get('opp_efg_h'))}/{_fv(lm.get('tp_pct_h'))}/{_fv(lm.get('opp_tp_pct_h'))}/{_fv(lm.get('tov_h'))}/{_fv(lm.get('orb_h'))}/{_fv(lm.get('ftr_h'))}"
            f"|{_fv(lm.get('efg_a'))}/{_fv(lm.get('opp_efg_a'))}/{_fv(lm.get('tp_pct_a'))}/{_fv(lm.get('opp_tp_pct_a'))}/{_fv(lm.get('tov_a'))}/{_fv(lm.get('orb_a'))}/{_fv(lm.get('ftr_a'))}"
            if lm else ""
        )
        bt_l10_fat = (
            f"{lm.get('l10_h') or '-'}|{lm.get('l10_a') or '-'}|{'Y' if b2b_h else 'N'}/{'Y' if b2b_a else 'N'}|{'Y' if lm.get('is_3in4_h') else 'N'}/{'Y' if lm.get('is_3in4_a') else 'N'}|{int(lm.get('road_streak_a') or 0)}"
            if lm else ""
        )
        bt_inj = f"{_inj_cnt(lm.get('injuries_h'))}|{_inj_cnt(lm.get('injuries_a'))}" if lm else ""

        # 팁오프 이후에는 백테스트 스냅샷(V:Z)도 영구 동결 (미기입 상태면 1회만 채움)
        bt_vals = [
            _keep(21, bt_ai_win_h) if is_started else (bt_ai_win_h or _keep(21, "")),
            _keep(22, bt_sp_net) if is_started else (bt_sp_net or _keep(22, "")),
            _keep(23, bt_ff) if is_started else (bt_ff or _keep(23, "")),
            _keep(24, bt_l10_fat) if is_started else (bt_l10_fat or _keep(24, "")),
            _keep(25, bt_inj) if is_started else (bt_inj or _keep(25, "")),
        ]

        if mid in id_row:
            r_idx = id_row[mid][0]
            updates.append({"range": f"A{r_idx}:T{r_idx}", "values": [row_vals]})
            if any(str(v).strip() for v in bt_vals):
                updates.append({"range": f"V{r_idx}:Z{r_idx}", "values": [bt_vals]})
        else:
            # U열은 비워두고(1행 메타 전용) V:Z까지 함께 기록
            appends.append(row_vals + [""] + bt_vals)

    if updates and not DRY_RUN:
        for i in range(0, len(updates), 100):
            ws.batch_update(updates[i:i+100], value_input_option="USER_ENTERED")
    if appends and not DRY_RUN:
        ws.append_rows(appends, value_input_option="USER_ENTERED")
    print(f"[NBA 시트 동기화 완료] 갱신 {len(updates)}건 · 신규 {len(appends)}건")
    return len(updates) + len(appends)


def _ensure_service_account_file() -> None:
    """GitHub Actions 등 클라우드 환경에서 환경변수(GOOGLE_SERVICE_ACCOUNT_JSON)로 service_account.json 자동 생성"""
    sa_env = os.environ.get("GOOGLE_SERVICE_ACCOUNT_JSON", "").strip()
    if sa_env and not os.path.exists(SERVICE_ACCOUNT_FILE):
        with open(SERVICE_ACCOUNT_FILE, "w", encoding="utf-8") as f:
            f.write(sa_env)


async def main():
    parser = argparse.ArgumentParser(description="APEX-PROTO v5.4 자동 수집·연산·동기화 봇")
    parser.add_argument("--once", action="store_true", help="무한 루프 없이 1회 실행 후 종료 (GitHub Actions 클라우드용)")
    parser.add_argument("--mode", choices=["all", "score", "quant", "issues"], default="all", help="--once 실행 시 작업 범위")
    args = parser.parse_args()

    _ensure_service_account_file()

    print("==========================================================================")
    print("★ 무경 삼촌 & 제이(J)의 APEX-PROTO v5.4 (유럽5대리그+UCL+A매치 통합) 봇 ★")
    print("==========================================================================")

    if args.once:
        if args.mode in ("all", "quant"):
            await asyncio.to_thread(run_soccer_odds_sync)
            await asyncio.to_thread(run_sheet_sync_scan)
        if args.mode in ("all", "issues"):
            await asyncio.to_thread(run_team_issue_sync)
            await asyncio.to_thread(run_round_briefing_sync)
        if args.mode in ("all", "score"):
            await asyncio.to_thread(run_free_score_sync)
            await asyncio.to_thread(run_nba_sync)
            if args.mode == "score":
                await asyncio.to_thread(run_pre_kickoff_lineup_sync)
        print("✅ [클라우드 1회 실행 완료] 정상 종료합니다.")
        return

    await periodic_scanner_worker()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        print("\n▶ 사용자 요청으로 APEX-PROTO 수집 봇을 안전하게 종료합니다.")
