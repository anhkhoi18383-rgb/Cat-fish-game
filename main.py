"""CAT FISH GAME - Pygame host + Flask-SocketIO multiplayer clients.

Run:
    pip install -r requirements_cat_fish.txt
    python cat_fish_multiplayer.py

The Pygame window is the host display. Players join from a browser at:
    http://HOST-IP:5000

Scoring: normal/lucky +1 after a correct answer; bomb -1 immediately; lucky then offers one card.
The server is authoritative: clients cannot choose their team or score in an
action event; the server derives the team from the Socket.IO session.
"""

from __future__ import annotations

import json
import math
import os
import random
import secrets
import socket
import threading
import time
from pathlib import Path
from typing import Any

import pygame
from flask import Flask, render_template_string, request
from flask_socketio import SocketIO

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------

HOST = os.getenv("CATFISH_HOST", "0.0.0.0")
PORT = int(os.getenv("CATFISH_PORT", "5000"))
WIDTH, HEIGHT = 1280, 800
MAX_ROUNDS = 10
RECONNECT_GRACE_SECONDS = 30
FISH_VISIBLE_SECONDS = 7.0
ANSWER_TIME_LIMIT = 5.0
STEAL_WINDOW_SECONDS = 3.0
RESULT_SECONDS = 2.2
QUESTION_FILE = Path(__file__).with_name("question_bank.json")

TEAM_INFO = {
    1: {"name": "ĐỘI CAM", "color": (255, 159, 67), "dark": (132, 70, 28), "light": (255, 218, 170)},
    2: {"name": "ĐỘI XANH DƯƠNG", "color": (65, 169, 255), "dark": (28, 77, 132), "light": (193, 229, 255)},
    3: {"name": "ĐỘI HỒNG", "color": (255, 105, 157), "dark": (132, 42, 79), "light": (255, 207, 224)},
    4: {"name": "ĐỘI XANH LÁ", "color": (67, 207, 134), "dark": (28, 104, 69), "light": (194, 255, 220)},
}

FISH_RULES = {
    "normal": {"label": "CÁ THƯỜNG", "points": 1, "color": (50, 177, 245), "symbol": "🐟"},
    "bomb": {"label": "CÁ BOM", "points": -1, "color": (246, 76, 76), "symbol": "💣"},
    "lucky": {"label": "CÁ MAY MẮN", "points": 1, "color": (186, 112, 255), "symbol": "★"},
}

# ---------------------------------------------------------------------------
# Flask + Socket.IO server state
# ---------------------------------------------------------------------------

app = Flask(__name__)
app.config["SECRET_KEY"] = os.getenv("CATFISH_SECRET", secrets.token_hex(24))
_socket_origins = os.getenv("CATFISH_CORS_ORIGINS", "*")
socketio = SocketIO(
    app,
    async_mode="threading",
    cors_allowed_origins=_socket_origins,
    ping_interval=25,
    ping_timeout=60,
    logger=False,
    engineio_logger=False,
)

state_lock = threading.RLock()

teams: dict[int, dict[str, Any]] = {
    team_id: {
        "sid": None,
        "token": None,
        "name": "",
        "ready": False,
        "disconnected_at": None,
        "buzz_until": 0.0,
        "last_action_at": 0.0,
    }
    for team_id in TEAM_INFO
}

game: dict[str, Any] = {
    "phase": "waiting",  # waiting, countdown, playing, question, steal, card_select, round_result, match_over
    "fish": None,
    "fish_expires_at": 0.0,
    "winner": None,
    "answer_team": None,
    "tried_teams": set(),
    "question": None,
    "question_seq": 0,
    "question_deadline": 0.0,
    "steal_deadline": 0.0,
    "cards_offered": [],
    "card_owner": None,
    "card_deadline": 0.0,
    "buzz_team": None,
    "buzz_until": 0.0,
    "round": 0,
    "scores": {team_id: 0 for team_id in TEAM_INFO},
    "message": "CHỌN ĐỘI, SẴN SÀNG VÀ CHỜ HOST BẮT ĐẦU!",
    "phase_until": 0.0,
    "next_fish_at": 0.0,
    "last_fish_type": None,
    "used_question_ids": set(),
}

CARD_DECK = [
    {"id": "bonus3", "label": "+3 ĐIỂM", "description": "Được cộng thêm 3 điểm.", "needs_target": False},
    {"id": "bonus2", "label": "+2 ĐIỂM", "description": "Được cộng thêm 2 điểm.", "needs_target": False},
    {"id": "swap_leader", "label": "ĐỔI ĐIỂM VỚI ĐỘI ĐẦU", "description": "Hoán đổi điểm của bạn với đội đang dẫn đầu.", "needs_target": False},
    {"id": "minus1", "label": "TRỪ 1 ĐIỂM", "description": "Chọn một đội bất kỳ để trừ 1 điểm.", "needs_target": True},
    {"id": "steal1", "label": "CƯỚP 1 ĐIỂM", "description": "Chuyển 1 điểm từ đội có điểm cao nhất sang đội bạn.", "needs_target": False},
]


def load_question_bank() -> list[dict[str, Any]]:
    """Load and validate teacher-provided multiple-choice questions."""
    try:
        raw = json.loads(QUESTION_FILE.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return []
    except (OSError, json.JSONDecodeError) as exc:
        print(f"Không đọc được {QUESTION_FILE.name}: {exc}")
        return []

    entries = raw.get("questions", []) if isinstance(raw, dict) else raw
    if not isinstance(entries, list):
        return []
    clean: list[dict[str, Any]] = []
    for index, item in enumerate(entries, start=1):
        if not isinstance(item, dict):
            continue
        prompt = str(item.get("question", "")).strip()
        options = item.get("options", {})
        answer = str(item.get("answer", "")).strip().upper()
        if isinstance(options, list):
            options = {chr(65 + i): str(value) for i, value in enumerate(options[:4])}
        if not isinstance(options, dict):
            continue
        normalized = {str(k).upper(): str(v).strip() for k, v in options.items() if str(k).upper() in ("A", "B", "C", "D") and str(v).strip()}
        if prompt and len(normalized) >= 2 and answer in normalized:
            clean.append({
                "id": str(item.get("id", index)),
                "question": prompt,
                "options": normalized,
                "answer": answer,
                "explanation": str(item.get("explanation", "")).strip(),
            })
    return clean


QUESTION_BANK = load_question_bank()


def _online_count_locked() -> int:
    return sum(1 for item in teams.values() if item["sid"] is not None)


def _public_state_locked() -> dict[str, Any]:
    now = time.monotonic()
    team_view = {}
    for team_id, item in teams.items():
        occupied = item["token"] is not None
        online = item["sid"] is not None
        grace_left = 0
        if not online and item["disconnected_at"] is not None:
            grace_left = max(0, int(RECONNECT_GRACE_SECONDS - (now - item["disconnected_at"])))
        team_view[team_id] = {
            "name": item["name"] or TEAM_INFO[team_id]["name"],
            "online": online,
            "occupied": occupied,
            "ready": bool(item["ready"]),
            "grace_seconds": grace_left,
            "buzzing": game["buzz_team"] == team_id and now < game["buzz_until"],
            "score": game["scores"][team_id],
        }

    remaining = 0
    if game["phase"] == "countdown":
        remaining = max(0, math.ceil(game["phase_until"] - now))
    elif game["phase"] == "playing" and game["fish"] is not None:
        remaining = max(0, math.ceil(game["fish_expires_at"] - now))
    elif game["phase"] == "question":
        remaining = max(0, math.ceil(game["question_deadline"] - now))
    elif game["phase"] == "steal":
        remaining = max(0, math.ceil(game["steal_deadline"] - now))
    elif game["phase"] == "card_select":
        remaining = max(0, math.ceil(game["card_deadline"] - now))

    fish = None
    if game["fish"] is not None:
        fish = {"type": game["fish"]["type"], "id": game["fish"]["id"]}

    return {
        "phase": game["phase"],
        "fish": fish,
        "winner": game["winner"],
        "answer_team": game["answer_team"],
        "tried_teams": sorted(game["tried_teams"]),
        "question": ({"id": game["question"]["id"], "question": game["question"]["question"],
                      "options": dict(game["question"]["options"])} if game["question"] else None),
        "question_seq": game["question_seq"],
        "cards_offered": [{k: card[k] for k in ("id", "label", "description", "needs_target")} for card in game["cards_offered"]],
        "card_owner": game["card_owner"],
        "buzz_team": game["buzz_team"] if now < game["buzz_until"] else None,
        "round": game["round"],
        "max_rounds": MAX_ROUNDS,
        "scores": dict(game["scores"]),
        "teams": team_view,
        "message": game["message"],
        "remaining_seconds": remaining,
        "last_fish_type": game["last_fish_type"],
        "online_count": _online_count_locked(),
    }


def get_game_state() -> dict[str, Any]:
    with state_lock:
        return _public_state_locked()


def broadcast_state() -> None:
    socketio.emit("game_state", get_game_state())


def _find_team_by_sid_locked(sid: str) -> int | None:
    for team_id, item in teams.items():
        if item["sid"] == sid:
            return team_id
    return None


def _clear_team_locked(team_id: int) -> None:
    teams[team_id].update({
        "sid": None,
        "token": None,
        "name": "",
        "ready": False,
        "disconnected_at": None,
        "buzz_until": 0.0,
        "last_action_at": 0.0,
    })


def _start_match_locked() -> tuple[bool, str]:
    global QUESTION_BANK
    QUESTION_BANK = load_question_bank()
    if not QUESTION_BANK:
        return False, "CHƯA CÓ CÂU HỎI HỢP LỆ. HÃY THÊM CÂU HỎI VÀO question_bank.json."
    online_teams = [item for item in teams.values() if item["sid"] is not None]
    if len(online_teams) < 2:
        return False, "CẦN ÍT NHẤT 2 ĐỘI ĐANG ONLINE ĐỂ BẮT ĐẦU."
    if not all(item["ready"] for item in online_teams):
        return False, "TẤT CẢ NGƯỜI CHƠI ĐANG ONLINE PHẢI SẴN SÀNG."

    game.update({
        "phase": "countdown",
        "fish": None,
        "fish_expires_at": 0.0,
        "winner": None,
        "answer_team": None,
        "tried_teams": set(),
        "question": None,
        "question_deadline": 0.0,
        "steal_deadline": 0.0,
        "cards_offered": [],
        "card_owner": None,
        "card_deadline": 0.0,
        "buzz_team": None,
        "buzz_until": 0.0,
        "round": 0,
        "scores": {team_id: 0 for team_id in TEAM_INFO},
        "message": "TRẬN ĐẤU SẮP BẮT ĐẦU!",
        "phase_until": time.monotonic() + 3.0,
        "next_fish_at": 0.0,
        "last_fish_type": None,
        "used_question_ids": set(),
    })
    return True, "ĐÃ BẮT ĐẦU TRẬN ĐẤU."


def _pick_question_locked() -> dict[str, Any] | None:
    unused = [q for q in QUESTION_BANK if q["id"] not in game["used_question_ids"]]
    if not unused:
        game["used_question_ids"] = set()
        unused = list(QUESTION_BANK)
    if not unused:
        return None
    selected = random.choice(unused)
    game["used_question_ids"].add(selected["id"])
    return selected


def _start_question_locked(team_id: int, now: float) -> bool:
    question = _pick_question_locked()
    if question is None:
        game["message"] = "KHÔNG TÌM THẤY CÂU HỎI HỢP LỆ."
        return False
    from_steal = game["phase"] == "steal"
    game["question_seq"] += 1
    game["answer_team"] = team_id
    game["question"] = question
    game["question_deadline"] = now + ANSWER_TIME_LIMIT
    game["steal_deadline"] = 0.0
    game["phase"] = "question"
    # Lock the steal to the first team whose bell reaches the server.
    game["buzz_team"] = team_id if from_steal else None
    game["buzz_until"] = now + ANSWER_TIME_LIMIT if from_steal else 0.0
    game["message"] = f"ĐỘI {team_id}: TRẢ LỜI TRONG {int(ANSWER_TIME_LIMIT)} GIÂY!"
    return True


def _finish_fish_locked(message: str, now: float) -> None:
    fish_type = game["fish"]["type"] if game["fish"] else game["last_fish_type"]
    game["last_fish_type"] = fish_type
    game["fish"] = None
    game["winner"] = game["answer_team"]
    game["answer_team"] = None
    game["question"] = None
    game["question_deadline"] = 0.0
    game["steal_deadline"] = 0.0
    game["cards_offered"] = []
    game["card_owner"] = None
    game["card_deadline"] = 0.0
    game["buzz_team"] = None
    game["buzz_until"] = 0.0
    game["phase"] = "round_result"
    game["phase_until"] = now + RESULT_SECONDS
    game["message"] = message


def _open_steal_window_locked(failed_team: int, now: float, reason: str) -> None:
    game["tried_teams"].add(failed_team)
    game["answer_team"] = None
    game["question"] = None
    game["question_deadline"] = 0.0
    game["buzz_team"] = None
    game["buzz_until"] = 0.0
    eligible = [team_id for team_id, item in teams.items()
                if item["sid"] is not None and team_id not in game["tried_teams"]]
    if not eligible:
        _finish_fish_locked("TẤT CẢ CÁC ĐỘI ĐỀU TRẢ LỜI SAI/HẾT GIỜ. CÁ ĐÃ BƠI ĐI!", now)
        return
    game["phase"] = "steal"
    game["steal_deadline"] = now + STEAL_WINDOW_SECONDS
    game["message"] = f"{reason} CÁC ĐỘI KHÁC ẤN CHUÔNG TRONG {int(STEAL_WINDOW_SECONDS)} GIÂY!"


def _apply_card_locked(team_id: int, card_id: str, target_team: int | None, now: float) -> str:
    card = next((item for item in game["cards_offered"] if item["id"] == card_id), None)
    if card is None:
        return "Thẻ bài không hợp lệ."
    if card["needs_target"]:
        if type(target_team) is not int or target_team not in TEAM_INFO or target_team == team_id:
            return "Hãy chọn một đội khác làm mục tiêu."
        game["scores"][target_team] = max(0, game["scores"][target_team] - 1)
        result = f"ĐỘI {team_id} DÙNG THẺ TRỪ 1 ĐIỂM ĐỘI {target_team}!"
    elif card_id in ("bonus3", "bonus2"):
        amount = 3 if card_id == "bonus3" else 2
        game["scores"][team_id] += amount
        result = f"ĐỘI {team_id} ĐƯỢC CỘNG THÊM {amount} ĐIỂM!"
    elif card_id == "swap_leader":
        leaders = sorted(game["scores"], key=lambda t: (-game["scores"][t], t))
        leader = next((t for t in leaders if t != team_id), team_id)
        game["scores"][team_id], game["scores"][leader] = game["scores"][leader], game["scores"][team_id]
        result = f"ĐỘI {team_id} ĐỔI ĐIỂM VỚI ĐỘI {leader}!"
    elif card_id == "steal1":
        leader = max((t for t in TEAM_INFO if t != team_id), key=lambda t: game["scores"][t], default=team_id)
        if leader != team_id and game["scores"][leader] > 0:
            game["scores"][leader] -= 1
            game["scores"][team_id] += 1
            result = f"ĐỘI {team_id} CƯỚP 1 ĐIỂM TỪ ĐỘI {leader}!"
        else:
            game["scores"][team_id] += 1
            result = f"KHÔNG CÓ ĐIỂM ĐỂ CƯỚP — ĐỘI {team_id} ĐƯỢC +1 ĐIỂM!"
    else:
        return "Thẻ bài chưa được hỗ trợ."
    _finish_fish_locked(result, now)
    return result


# ---------------------------------------------------------------------------
# Browser controller
# ---------------------------------------------------------------------------

HTML = r"""<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, maximum-scale=1, viewport-fit=cover">
<title>CAT FISH GAME — Người chơi</title>
<script src="https://cdn.socket.io/4.7.5/socket.io.min.js"></script>
<style>
:root{
  color-scheme:dark;--ink:#f5f8ff;--muted:#a9bdd5;--gold:#ffd477;
  --ocean:#0b1728;--panel:rgba(20,38,61,.88);--line:rgba(190,220,255,.16);
}
*{box-sizing:border-box}
html{min-height:100%;background:var(--ocean)}
body{
  position:relative;isolation:isolate;margin:0;min-height:100vh;padding:26px 15px 34px;
  overflow-x:hidden;color:var(--ink);text-align:center;
  background:radial-gradient(ellipse at 50% -12%,#355c7d 0%,#1b3856 35%,#10243b 68%,#091526 100%);
  font-family:Inter,ui-sans-serif,system-ui,-apple-system,"Segoe UI",Arial,sans-serif;
}
body:before,body:after{content:"";position:fixed;z-index:-1;pointer-events:none;border-radius:50%;filter:blur(2px)}
body:before{width:340px;height:340px;left:-180px;top:18%;background:radial-gradient(circle,#39b6d522,transparent 70%)}
body:after{width:420px;height:420px;right:-230px;bottom:2%;background:radial-gradient(circle,#8b75ff20,transparent 70%)}
main{width:min(100%,560px);margin:auto}
h1{margin:3px 0 5px;color:#ffe3a2;font-size:clamp(28px,6vw,39px);line-height:1.12;letter-spacing:1.2px;text-shadow:0 4px 24px #ffc96d35}
.sub{color:#c6d9ec;margin:0 0 19px;font-size:12px;font-weight:800;letter-spacing:2px}
.panel{
  position:relative;overflow:hidden;padding:20px;margin:12px 0;
  border:1px solid var(--line);border-radius:26px;
  background:linear-gradient(155deg,rgba(30,55,82,.94),rgba(12,27,47,.94));
  box-shadow:0 22px 55px #02091670,inset 0 1px #ffffff12;
  backdrop-filter:blur(14px);
}
.panel:before{content:"";position:absolute;inset:0 12% auto;height:1px;background:linear-gradient(90deg,transparent,#c8e6ff66,transparent)}
.connection{display:inline-flex;align-items:center;justify-content:center;min-height:31px;margin:0 0 12px;padding:6px 12px;border-radius:99px;background:#081729aa;color:#b5c8de;font-size:12px;font-weight:700}
.connection.ok{color:#82f1bd;background:#0c382f88}.connection.bad{color:#ffadb0;background:#481f3188}
.status{font-weight:900;font-size:clamp(19px,4vw,23px);color:var(--gold);margin:2px 0 8px;text-shadow:0 2px 16px #ffc85c25}
.message{min-height:48px;display:grid;place-items:center;padding:10px 13px;border:1px solid #ffffff12;border-radius:15px;background:#08192b99;color:#d9eaff;font-size:13px;font-weight:650;line-height:1.5;margin:14px 0 0}
#choose>p{color:#c3d5e8;font-size:13px;margin:8px 0}
.teams{display:grid;grid-template-columns:1fr 1fr;gap:10px;margin-top:13px}
.team{
  position:relative;overflow:hidden;min-height:82px;border:1px solid color-mix(in srgb,var(--c) 70%,white 10%);
  background:linear-gradient(145deg,color-mix(in srgb,var(--c) 28%,#152b44),#12223a);
  color:#fff;padding:13px 8px;border-radius:17px;font-size:15px;font-weight:900;
  box-shadow:inset 0 1px #ffffff18,0 7px 16px #02091430;
  transition:transform .16s ease,border-color .16s ease,filter .16s ease;
}
.team:after{content:"";position:absolute;width:80px;height:80px;border-radius:50%;right:-32px;top:-38px;background:#ffffff0d}
.team small{position:relative;display:block;font-weight:600;font-size:11px;opacity:.88;margin-top:6px}
.team:not(:disabled):hover{transform:translateY(-2px);border-color:var(--c);filter:brightness(1.13)}
.name{width:100%;padding:14px 15px;border-radius:14px;border:1px solid #ffffff29;background:#08182a;color:white;font-size:16px;margin:9px 0 5px;outline:none;transition:border-color .18s,box-shadow .18s}
.name:focus{border-color:#7fcaff;box-shadow:0 0 0 3px #71c7ff22}
.primary,.secondary,.action{width:100%;border:0;border-radius:16px;padding:16px 12px;margin:8px 0;font-weight:900;touch-action:manipulation;cursor:pointer;transition:transform .15s ease,filter .15s ease,box-shadow .15s ease}
.primary{background:linear-gradient(135deg,#62f0b3,#1cb982);color:#063522;font-size:17px;box-shadow:0 5px 0 #08734f,0 13px 25px #0d9e7130}
.secondary{background:linear-gradient(135deg,#334e6c,#233c59);color:#e6f2ff;font-size:13px;border:1px solid #ffffff18}
.actions{display:grid;grid-template-columns:1fr 1fr;gap:11px;margin:10px 0 2px}
.action{min-height:96px;margin:4px 0;font-size:17px;line-height:1.45}
.claim{background:linear-gradient(145deg,#5af0b0,#0d9b70);color:#052e20;box-shadow:0 5px 0 #08734c,0 13px 24px #0b9c6d30}
.bell{background:linear-gradient(145deg,#ff9ca8,#de4567);color:#fff;box-shadow:0 5px 0 #962f49,0 13px 24px #cb3b5b35}
.primary:not(:disabled):hover,.action:not(:disabled):hover,.secondary:not(:disabled):hover{filter:brightness(1.08);transform:translateY(-2px)}
.primary:active,.action:active,.secondary:active{transform:translateY(3px);box-shadow:none}
button:disabled{cursor:not-allowed;opacity:.36;filter:grayscale(.7);box-shadow:none}
button:focus-visible{outline:3px solid #fff2a7;outline-offset:3px}
.hidden{display:none!important}
.info{display:grid;grid-template-columns:repeat(3,1fr);gap:8px;margin:13px 0 6px}
.stat{background:linear-gradient(145deg,#ffffff12,#ffffff06);border:1px solid #ffffff10;border-radius:15px;padding:11px 5px}
.stat b{display:block;font-size:22px;color:var(--gold);font-variant-numeric:tabular-nums}
.stat span{font-size:10px;font-weight:800;letter-spacing:.5px;color:var(--muted)}
.teamlist{display:grid;gap:8px;text-align:left;margin-top:14px}
.teamrow{display:flex;justify-content:space-between;gap:8px;align-items:center;background:#ffffff09;border:1px solid #ffffff0c;padding:11px 12px;border-radius:13px;font-size:12px}
.teamrow span:first-child{font-weight:750;color:#e4effb}
.dot{display:inline-block;width:8px;height:8px;border-radius:50%;margin-right:7px;background:#718096;box-shadow:0 0 0 3px #71809622}
.dot.on{background:#45e3a3;box-shadow:0 0 0 3px #45e3a322}.dot.ready{background:#ffd477;box-shadow:0 0 0 3px #ffd47722}
.foot{font-size:11px;color:#9fb5cd;line-height:1.65;margin:16px 8px}
.quiz{margin-top:16px;padding:16px;border-radius:18px;background:linear-gradient(145deg,#0a1d32,#102844);border:1px solid #f5ce7650;text-align:left;box-shadow:inset 0 1px #ffffff0d}
.quiz h3{color:#ffdc91;margin:0 0 10px;font-size:13px;letter-spacing:.8px}
.quiz p{font-weight:800;line-height:1.55;margin:8px 0 13px;color:#f3f7fc;font-size:14px}
.option{display:block;width:100%;text-align:left;margin:8px 0;padding:13px 14px;border-radius:13px;border:1px solid #ffffff20;background:linear-gradient(120deg,#294766,#203953);color:#f5f9ff;font-size:13px;line-height:1.45;transition:background .15s,border-color .15s}
.option:not(:disabled):hover{border-color:#8fd5ff;background:#2c5273}
.option:disabled{opacity:.65}
.cards{display:grid;grid-template-columns:1fr;gap:9px;margin-top:11px}
.cardbtn{background:linear-gradient(135deg,#644d9b,#302552);border:1px solid #c9a8ff80;color:white;border-radius:15px;padding:15px;text-align:left;box-shadow:inset 0 1px #ffffff18}
.cardbtn b{display:block;color:#ffe39c;margin-bottom:5px;font-size:13px}
.cardbtn small{color:#e5dafa;line-height:1.45}
.target{width:100%;padding:11px;border-radius:12px;background:#172b43;color:white;border:1px solid #ffffff40;margin-top:9px}
@media(max-width:380px){
  body{padding:18px 10px 25px}.panel{padding:15px;border-radius:21px}
  .teams{gap:8px}.team{min-height:76px;font-size:14px}.action{min-height:78px;font-size:15px}
  .stat span{font-size:9px}.teamrow{font-size:11px}
}
@media(prefers-reduced-motion:reduce){*,*:before,*:after{animation:none!important;transition:none!important}}

</style>
</head>
<body><main>
<h1>🐱 CAT FISH GAME 🐟</h1><p class="sub">BẢNG ĐIỀU KHIỂN NGƯỜI CHƠI</p>
<section class="panel">
<p id="connection" class="connection">Đang kết nối máy chủ...</p>
<div id="status" class="status">Chưa tham gia đội</div>
<div id="choose">
<p>Nhập tên hiển thị và chọn một đội còn trống</p>
<input id="playerName" class="name" maxlength="18" placeholder="Tên người chơi (tối đa 18 ký tự)" autocomplete="nickname">
<div class="teams">
<button class="team" style="--c:#ff9f43" data-team="1" onclick="joinTeam(1)">🧡 ĐỘI 1<small id="team1">Đang tải...</small></button>
<button class="team" style="--c:#41a9ff" data-team="2" onclick="joinTeam(2)">💙 ĐỘI 2<small id="team2">Đang tải...</small></button>
<button class="team" style="--c:#ff699d" data-team="3" onclick="joinTeam(3)">🩷 ĐỘI 3<small id="team3">Đang tải...</small></button>
<button class="team" style="--c:#43cf86" data-team="4" onclick="joinTeam(4)">💚 ĐỘI 4<small id="team4">Đang tải...</small></button>
</div>
</div>
<div id="controls" class="hidden">
<div class="info">
<div class="stat"><b id="myScore">0</b><span>ĐIỂM CỦA BẠN</span></div>
<div class="stat"><b id="round">0/10</b><span>VÒNG CHƠI</span></div>
<div class="stat"><b id="timer">—</b><span>THỜI GIAN</span></div>
</div>
<button id="ready" class="primary" onclick="toggleReady()">✓ SẴN SÀNG</button>
<div class="actions">
<button id="claim" class="action claim" onclick="sendAction('GIÀNH')">🐟<br>GIÀNH CÁ</button>
<button id="bell" class="action bell" onclick="sendAction('CHUÔNG')">🔔<br>ẤN CHUÔNG</button>
</div>
<button class="secondary" onclick="leaveTeam()">RỜI ĐỘI</button>
<div id="questionBox" class="quiz hidden">
  <h3 id="quizTitle">CÂU HỎI</h3><p id="questionText"></p>
  <div id="questionOptions"></div>
</div>
<div id="cardsBox" class="quiz hidden">
  <h3>🍀 CHỌN 1 TRONG 3 THẺ MAY MẮN</h3>
  <div id="cardOptions" class="cards"></div>
  <div id="targetBox" class="hidden"><p>Chọn đội chịu hiệu ứng:</p><div id="targetOptions"></div></div>
</div>
</div>
<p id="message" class="message">Đang chờ dữ liệu từ máy chủ...</p>
<div class="teamlist" id="teamlist"></div>
</section>
<p class="foot">Mỗi đội có một vị trí. Host bắt đầu trận trên màn hình Pygame khi ít nhất 2 đội đã online và tất cả người chơi online đã sẵn sàng.</p>
</main>
<script>
const socket = io({transports:['websocket','polling'], reconnection:true, reconnectionAttempts:Infinity, reconnectionDelay:700});
let myTeam = 0, latestState = null, pendingJoin = false, previousPhase = '', previousFishId = null, previousFishType = null, lastQuestionKey = '', lastCardsKey = '';
function sound(kind){try{const Ctx=window.AudioContext||window.webkitAudioContext;if(!Ctx)return;const ctx=new Ctx(),osc=ctx.createOscillator(),gain=ctx.createGain();osc.connect(gain);gain.connect(ctx.destination);osc.type=kind==='boom'?'sawtooth':'sine';osc.frequency.setValueAtTime(kind==='boom'?105:880,ctx.currentTime);if(kind==='boom')osc.frequency.exponentialRampToValueAtTime(48,ctx.currentTime+.35);gain.gain.setValueAtTime(.0001,ctx.currentTime);gain.gain.exponentialRampToValueAtTime(kind==='boom'?.22:.12,ctx.currentTime+.02);gain.gain.exponentialRampToValueAtTime(.0001,ctx.currentTime+(kind==='boom'?.42:.16));osc.start();osc.stop(ctx.currentTime+(kind==='boom'?.45:.18));}catch(e){}}
const $ = id => document.getElementById(id);
function setConnection(text, cls=''){ $('connection').textContent=text; $('connection').className='connection '+cls; }
function joinTeam(team){
  if(!socket.connected){alert('Chưa kết nối được máy chủ.');return;}
  const name = ($('playerName').value || '').trim().slice(0,18) || ('Người chơi '+team);
  pendingJoin = true;
  socket.emit('join_team',{team,name,token:localStorage.getItem('catfish_token')||''});
}
function toggleReady(){ socket.emit('ready_toggle'); }
function sendAction(action){ if(myTeam) socket.emit('player_action',{action}); }
function answerQuestion(choice, questionId, questionSeq){ socket.emit('answer_question',{choice,question_id:questionId,question_seq:questionSeq}); }
function chooseCard(cardId){ socket.emit('choose_card',{card_id:cardId}); }
function chooseTarget(team){ socket.emit('choose_card',{card_id:'minus1',target_team:Number(team)}); }
function leaveTeam(){ socket.emit('leave_team'); }
socket.on('connect',()=>{
  setConnection('🟢 Đã kết nối máy chủ','ok');
  const team=Number(localStorage.getItem('catfish_team')||0), token=localStorage.getItem('catfish_token')||'';
  if(team>=1&&team<=4&&token) socket.emit('join_team',{team,name:'',token});
});
socket.on('disconnect',()=>setConnection('🔴 Mất kết nối — đang thử kết nối lại...','bad'));
socket.on('connect_error',()=>setConnection('🟠 Không kết nối được máy chủ','bad'));
socket.on('joined',data=>{
  myTeam=Number(data.team); pendingJoin=false;
  localStorage.setItem('catfish_team',String(myTeam)); localStorage.setItem('catfish_token',data.token);
  $('choose').classList.add('hidden'); $('controls').classList.remove('hidden');
  $('status').textContent='BẠN ĐANG Ở ĐỘI '+myTeam;
  renderState(latestState);
});
socket.on('join_error',message=>{pendingJoin=false;alert(message);});
socket.on('left',()=>{
  myTeam=0;localStorage.removeItem('catfish_team');localStorage.removeItem('catfish_token');
  $('controls').classList.add('hidden');$('choose').classList.remove('hidden');$('status').textContent='Chưa tham gia đội';
  renderState(latestState);
});
socket.on('action_feedback',message=>{ $('message').textContent=message; });
socket.on('ready_feedback',message=>{ $('message').textContent=message; });
socket.on('answer_feedback',message=>{ $('message').textContent=message; });
socket.on('card_feedback',message=>{ $('message').textContent=message; });
socket.on('game_state',data=>{if(data.phase==='round_result'&&previousPhase!=='round_result'&&data.winner!==null){sound(data.last_fish_type==='bomb'?'boom':'ting');}if(data.fish&&data.fish.id!==previousFishId){previousFishId=data.fish.id;previousFishType=data.fish.type;}previousPhase=data.phase;latestState=data;renderState(data);});
function renderState(data){
 if(!data)return;
 $('message').textContent=data.message||'';
 $('round').textContent=(data.round||0)+'/'+(data.max_rounds||10);
 $('timer').textContent=data.remaining_seconds>0?data.remaining_seconds+'s':'—';
 const my=data.teams&&data.teams[myTeam]?data.teams[myTeam]:null;
 if(myTeam&&my){
   $('myScore').textContent=data.scores[myTeam]??0;
   $('ready').textContent=my.ready?'✓ ĐÃ SẴN SÀNG':'✓ SẴN SÀNG';
   $('ready').disabled=['countdown','playing','question','steal','card_select','round_result'].includes(data.phase);
 }
 for(let id=1;id<=4;id++){
   const t=data.teams[id], button=document.querySelector('[data-team="'+id+'"]');
   if(t){$('team'+id).textContent=t.online?(t.ready?'Đang online · Sẵn sàng':'Đang online'):(t.occupied?'Mất kết nối · '+t.grace_seconds+'s':'Còn trống');
     button.disabled=(t.occupied&&!t.online) || (t.online&&id!==myTeam) || (myTeam!==0&&id!==myTeam) || ['countdown','playing','question','steal','card_select','round_result'].includes(data.phase);
   }
 }
 const activeFish=data.phase==='playing'&&!!data.fish;
 const stealPhase=data.phase==='steal';
 const hasTried=(data.tried_teams||[]).includes(myTeam);
 $('claim').disabled=!(myTeam&&activeFish);
 $('bell').disabled=!(myTeam&&stealPhase&&!hasTried&&data.teams[myTeam]&&data.teams[myTeam].online);
 // Question is visible to everyone, but only the team holding the fish can answer.
 const isQuestion=data.phase==='question'&&!!data.question;
 $('questionBox').classList.toggle('hidden',!isQuestion);
 if(isQuestion){
   $('quizTitle').textContent=(data.answer_team===myTeam?'⏱ ĐẾN LƯỢT ĐỘI BẠN':'ĐỘI '+data.answer_team+' ĐANG TRẢ LỜI')+' · '+data.remaining_seconds+' GIÂY';
   const questionKey=[data.fish&&data.fish.id,data.question_seq,data.question.id,data.answer_team].join('-');
   if(lastQuestionKey!==questionKey){
     lastQuestionKey=questionKey;$('questionText').textContent=data.question.question;$('questionOptions').innerHTML='';
     for(const [key,value] of Object.entries(data.question.options)){
       const b=document.createElement('button');b.className='option';b.textContent=key+'. '+value;
       b.disabled=data.answer_team!==myTeam;b.onclick=()=>{answerQuestion(key,data.question.id,data.question_seq);for(const option of $('questionOptions').children)option.disabled=true;};$('questionOptions').append(b);
     }
   }
 }else{lastQuestionKey='';}
 const selecting=data.phase==='card_select'&&data.card_owner===myTeam;
 $('cardsBox').classList.toggle('hidden',!(data.phase==='card_select'&&data.card_owner===myTeam));
 if(selecting){
   const cardsKey=data.card_owner+'-'+(data.cards_offered||[]).map(c=>c.id).join(',');
   if(lastCardsKey!==cardsKey){
     lastCardsKey=cardsKey;$('cardOptions').innerHTML='';$('targetBox').classList.add('hidden');
     for(const card of data.cards_offered||[]){
       const b=document.createElement('button');b.className='cardbtn';
       const title=document.createElement('b');title.textContent=card.label;
       const desc=document.createElement('small');desc.textContent=card.description;
       b.append(title,desc);
       b.onclick=()=>{
         if(card.needs_target){
           $('targetBox').classList.remove('hidden');$('targetOptions').innerHTML='';
           for(let id=1;id<=4;id++){
             if(id===myTeam)continue;
             const target=document.createElement('button');target.className='option';
             target.textContent='ĐỘI '+id+' · '+(data.teams[id].name||'')+' ('+data.scores[id]+' điểm)';
             target.onclick=()=>chooseTarget(id);$('targetOptions').append(target);
           }
         }else chooseCard(card.id);
       };
       $('cardOptions').append(b);
     }
   }
 }else{lastCardsKey='';}
 $('teamlist').innerHTML='';
 for(let id=1;id<=4;id++){
   const t=data.teams[id];if(!t)continue;
   const row=document.createElement('div');row.className='teamrow';
   const left=document.createElement('span');left.textContent='ĐỘI '+id+' · '+t.name;
   const right=document.createElement('span');
   const dot=document.createElement('i');dot.className='dot '+(t.online?(t.ready?'ready':'on'):'');
   right.append(dot,document.createTextNode(t.online?(t.ready?'Sẵn sàng':'Online'):(t.occupied?'Đang kết nối lại':'Offline')));
   row.append(left,right);$('teamlist').append(row);
 }
}
</script></body></html>"""


@app.route("/")
def home():
    return render_template_string(HTML)


@app.route("/health")
def health():
    snapshot = get_game_state()
    return {"ok": True, "game_phase": snapshot["phase"], "online": snapshot["online_count"]}


@socketio.on("connect")
def on_connect():
    socketio.emit("game_state", get_game_state(), to=request.sid)


@socketio.on("join_team")
def on_join_team(data: Any):
    if not isinstance(data, dict):
        socketio.emit("join_error", "Dữ liệu tham gia không hợp lệ.", to=request.sid)
        return
    team_id = data.get("team")
    if type(team_id) is not int or team_id not in teams:
        socketio.emit("join_error", "Đội không hợp lệ.", to=request.sid)
        return

    name = str(data.get("name", "")).strip()[:18]
    token = str(data.get("token", ""))[:100]
    now = time.monotonic()

    with state_lock:
        # A browser reconnecting with its own token may reclaim its seat.
        current_team = _find_team_by_sid_locked(request.sid)
        if current_team is not None and current_team != team_id:
            socketio.emit("join_error", "Bạn đã ở trong một đội khác. Hãy rời đội trước.", to=request.sid)
            return

        if game["phase"] in ("countdown", "playing", "round_result") and teams[team_id]["token"] != token:
            socketio.emit("join_error", "Trận đấu đang diễn ra, vui lòng đợi trận sau.", to=request.sid)
            return

        item = teams[team_id]
        same_owner = bool(token) and item["token"] == token

        if item["sid"] is not None and item["sid"] != request.sid:
            socketio.emit("join_error", "Đội này đã có người tham gia.", to=request.sid)
            return

        if item["token"] is not None and not same_owner:
            disconnected_at = item["disconnected_at"]
            grace_active = disconnected_at is not None and now - disconnected_at < RECONNECT_GRACE_SECONDS
            if grace_active or item["sid"] is not None:
                socketio.emit("join_error", "Đội đang được giữ chỗ để người chơi kết nối lại.", to=request.sid)
                return
            _clear_team_locked(team_id)
            item = teams[team_id]

        if same_owner:
            item["sid"] = request.sid
            item["disconnected_at"] = None
            if name:
                item["name"] = name
        else:
            new_token = secrets.token_urlsafe(24)
            item.update({
                "sid": request.sid,
                "token": new_token,
                "name": name or f"Người chơi {team_id}",
                "ready": False,
                "disconnected_at": None,
                "buzz_until": 0.0,
                "last_action_at": 0.0,
            })
            token = new_token

    socketio.emit("joined", {"team": team_id, "token": token}, to=request.sid)
    broadcast_state()


@socketio.on("ready_toggle")
def on_ready_toggle():
    with state_lock:
        team_id = _find_team_by_sid_locked(request.sid)
        if team_id is None:
            socketio.emit("ready_feedback", "Bạn cần chọn đội trước.", to=request.sid)
            return
        if game["phase"] not in ("waiting", "match_over"):
            socketio.emit("ready_feedback", "Không thể thay đổi trạng thái sẵn sàng khi trận đang diễn ra.", to=request.sid)
            return
        teams[team_id]["ready"] = not teams[team_id]["ready"]
        msg = "Đội đã sẵn sàng!" if teams[team_id]["ready"] else "Đội đã bỏ trạng thái sẵn sàng."
    socketio.emit("ready_feedback", msg, to=request.sid)
    broadcast_state()


@socketio.on("player_action")
def on_player_action(data: Any):
    if not isinstance(data, dict):
        return
    action = data.get("action")
    if action not in ("GIÀNH", "CHUÔNG"):
        return

    feedback = ""
    now = time.monotonic()
    with state_lock:
        team_id = _find_team_by_sid_locked(request.sid)
        if team_id is None:
            feedback = "Bạn chưa tham gia đội."
        elif now - teams[team_id]["last_action_at"] < 0.08:
            feedback = "Thao tác quá nhanh, hãy thử lại."
        elif action == "GIÀNH":
            if game["phase"] != "playing" or game["fish"] is None:
                feedback = "Hiện tại chưa thể giành cá."
            else:
                teams[team_id]["last_action_at"] = now
                fish_type = game["fish"]["type"]
                game["tried_teams"] = {team_id}
                if fish_type == "bomb":
                    game["scores"][team_id] = max(0, game["scores"][team_id] - 1)
                    game["answer_team"] = team_id
                    _finish_fish_locked(f"💥 BOOM! ĐỘI {team_id} BẮT TRÚNG CÁ BOM, -1 ĐIỂM!", now)
                    feedback = game["message"]
                else:
                    _start_question_locked(team_id, now)
                    feedback = f"Đội {team_id} đã giành cá. Hãy trả lời trong {int(ANSWER_TIME_LIMIT)} giây!"
        else:  # CHUÔNG: chỉ dùng để cướp quyền trả lời trong cửa sổ 3 giây
            if game["phase"] != "steal":
                feedback = "Chuông chỉ dùng khi đang mở lượt cướp cá."
            elif team_id in game["tried_teams"]:
                feedback = "Đội bạn đã trả lời lượt cá này, không thể cướp lại."
            elif now >= game["steal_deadline"]:
                feedback = "Đã hết thời gian cướp cá."
            else:
                teams[team_id]["last_action_at"] = now
                if _start_question_locked(team_id, now):
                    feedback = f"🔔 ĐỘI {team_id} NHANH NHẤT! ĐỘI BẠN ĐƯỢC QUYỀN TRẢ LỜI!"
                else:
                    feedback = game["message"]

    socketio.emit("action_feedback", feedback, to=request.sid)
    broadcast_state()


@socketio.on("answer_question")
def on_answer_question(data: Any):
    if not isinstance(data, dict):
        return
    choice = str(data.get("choice", "")).strip().upper()
    question_id = str(data.get("question_id", ""))[:80]
    question_seq = data.get("question_seq")
    now = time.monotonic()
    with state_lock:
        team_id = _find_team_by_sid_locked(request.sid)
        if team_id is None or game["phase"] != "question" or game["answer_team"] != team_id:
            feedback = "Đội bạn hiện không có quyền trả lời câu hỏi."
        elif (game["question"] is None or question_id != game["question"]["id"]
              or type(question_seq) is not int or question_seq != game["question_seq"]):
            feedback = "Câu hỏi đã thay đổi. Hãy chọn đáp án của câu hỏi hiện tại."
        elif now >= game["question_deadline"]:
            _open_steal_window_locked(team_id, now, f"ĐỘI {team_id} ĐÃ HẾT GIỜ!")
            feedback = "Đã hết 5 giây trả lời. Các đội khác có thể ấn chuông!"
        elif game["question"] is None or choice not in game["question"]["options"]:
            feedback = "Đáp án không hợp lệ."
        elif choice == game["question"]["answer"]:
            fish_type = game["fish"]["type"] if game["fish"] else "normal"
            game["scores"][team_id] += 1
            game["last_fish_type"] = fish_type
            if fish_type == "lucky":
                game["fish"] = None
                game["question"] = None
                game["question_deadline"] = 0.0
                game["answer_team"] = team_id
                game["card_owner"] = team_id
                game["card_deadline"] = now + 10.0
                game["cards_offered"] = random.sample(CARD_DECK, 3)
                game["phase"] = "card_select"
                game["message"] = f"🍀 ĐỘI {team_id} TRẢ LỜI ĐÚNG! +1 ĐIỂM VÀ ĐƯỢC CHỌN 1 THẺ MAY MẮN!"
                feedback = game["message"]
            else:
                game["answer_team"] = team_id
                _finish_fish_locked(f"✅ ĐỘI {team_id} TRẢ LỜI ĐÚNG! +1 ĐIỂM!", now)
                feedback = game["message"]
        else:
            _open_steal_window_locked(team_id, now, f"ĐỘI {team_id} TRẢ LỜI SAI!")
            feedback = "Sai rồi! Các đội khác có 3 giây để ấn chuông cướp cá."

    socketio.emit("answer_feedback", feedback, to=request.sid)
    broadcast_state()


@socketio.on("choose_card")
def on_choose_card(data: Any):
    if not isinstance(data, dict):
        return
    card_id = str(data.get("card_id", ""))[:40]
    target = data.get("target_team")
    if target is not None and type(target) is not int:
        target = None
    now = time.monotonic()
    with state_lock:
        team_id = _find_team_by_sid_locked(request.sid)
        if team_id is None or game["phase"] != "card_select" or game["card_owner"] != team_id:
            feedback = "Đội bạn không có quyền chọn thẻ lúc này."
        else:
            feedback = _apply_card_locked(team_id, card_id, target, now)
    socketio.emit("card_feedback", feedback, to=request.sid)
    broadcast_state()


@socketio.on("leave_team")
def on_leave_team():
    with state_lock:
        team_id = _find_team_by_sid_locked(request.sid)
        if team_id is None:
            socketio.emit("left", to=request.sid)
            return
        _clear_team_locked(team_id)
        if game["buzz_team"] == team_id:
            game["buzz_team"] = None
            game["buzz_until"] = 0.0
        game["message"] = f"ĐỘI {team_id} ĐÃ RỜI PHÒNG."
    socketio.emit("left", to=request.sid)
    broadcast_state()


@socketio.on("disconnect")
def on_disconnect():
    now = time.monotonic()
    with state_lock:
        team_id = _find_team_by_sid_locked(request.sid)
        if team_id is None:
            return
        item = teams[team_id]
        item["sid"] = None
        item["disconnected_at"] = now
        item["ready"] = False
        if game["buzz_team"] == team_id:
            game["buzz_team"] = None
            game["buzz_until"] = 0.0
        game["message"] = f"ĐỘI {team_id} MẤT KẾT NỐI — GIỮ CHỖ {RECONNECT_GRACE_SECONDS} GIÂY."
    broadcast_state()


# ---------------------------------------------------------------------------
# Game engine (runs on the Pygame host thread)
# ---------------------------------------------------------------------------


def update_game(now: float) -> bool:
    """Advance the authoritative game state. Return True when it changed."""
    changed = False
    with state_lock:
        # Release disconnected seats after the reconnect grace period.
        for team_id, item in teams.items():
            if item["sid"] is None and item["disconnected_at"] is not None:
                if now - item["disconnected_at"] >= RECONNECT_GRACE_SECONDS:
                    _clear_team_locked(team_id)
                    changed = True

        if game["phase"] == "countdown" and now >= game["phase_until"]:
            game["phase"] = "playing"
            game["message"] = "SẴN SÀNG... CHỜ CÁ XUẤT HIỆN!"
            game["next_fish_at"] = now + random.uniform(1.5, 3.0)
            changed = True

        elif game["phase"] == "playing":
            if game["fish"] is None and now >= game["next_fish_at"]:
                fish_type = random.choices(
                    ["normal", "bomb", "lucky"], weights=[75, 15, 10], k=1
                )[0]
                game["fish"] = {"type": fish_type, "id": secrets.token_hex(4)}
                game["round"] += 1
                game["fish_expires_at"] = now + FISH_VISIBLE_SECONDS
                game["tried_teams"] = set()
                game["answer_team"] = None
                game["question"] = None
                game["message"] = "🐟 CÁ XUẤT HIỆN! NHANH TAY GIÀNH CÁ!"
                changed = True
            elif game["fish"] is not None and now >= game["fish_expires_at"]:
                _finish_fish_locked("CÁ ĐÃ BƠI ĐI! KHÔNG ĐỘI NÀO GIÀNH ĐƯỢC.", now)
                changed = True

        elif game["phase"] == "question" and now >= game["question_deadline"]:
            failed_team = game["answer_team"]
            if failed_team is not None:
                _open_steal_window_locked(failed_team, now, f"ĐỘI {failed_team} HẾT 5 GIÂY TRẢ LỜI!")
            changed = True

        elif game["phase"] == "steal" and now >= game["steal_deadline"]:
            _finish_fish_locked("HẾT 3 GIÂY CƯỚP CÁ! KHÔNG ĐỘI NÀO ẤN CHUÔNG KỊP.", now)
            changed = True

        elif game["phase"] == "card_select" and now >= game["card_deadline"]:
            owner = game["card_owner"]
            available = list(game["cards_offered"])
            if owner is not None and available:
                choice = random.choice(available)
                # A target card defaults to the current leader other than its owner.
                target = None
                if choice["needs_target"]:
                    target = max((t for t in TEAM_INFO if t != owner), key=lambda t: game["scores"][t], default=owner)
                _apply_card_locked(owner, choice["id"], target, now)
                game["message"] += " (HỆ THỐNG TỰ CHỌN DO HẾT GIỜ.)"
            changed = True

        elif game["phase"] == "round_result" and now >= game["phase_until"]:
            if game["round"] >= MAX_ROUNDS:
                game["phase"] = "match_over"
                ranking = sorted(game["scores"].items(), key=lambda pair: (-pair[1], pair[0]))
                best_score = ranking[0][1]
                winners = [str(team_id) for team_id, score in ranking if score == best_score]
                if len(winners) == 1:
                    game["message"] = f"🏆 CHIẾN THẮNG: ĐỘI {winners[0]} VỚI {best_score} ĐIỂM!"
                else:
                    game["message"] = f"🏆 HÒA NHAU! CÁC ĐỘI: {', '.join(winners)} — {best_score} ĐIỂM!"
                for item in teams.values():
                    item["ready"] = False
            else:
                game["phase"] = "playing"
                game["winner"] = None
                game["tried_teams"] = set()
                game["message"] = "CHUẨN BỊ LƯỢT TIẾP THEO..."
                game["next_fish_at"] = now + random.uniform(1.8, 3.6)
            changed = True

    return changed


# ---------------------------------------------------------------------------
# Pygame display
# ---------------------------------------------------------------------------

pygame.init()
pygame.display.set_caption("CAT FISH GAME — Multiplayer Host")
try:
    screen = pygame.display.set_mode((WIDTH, HEIGHT), getattr(pygame, "SCALED", 0) | pygame.RESIZABLE)
except pygame.error:
    screen = pygame.display.set_mode((WIDTH, HEIGHT))
clock = pygame.time.Clock()

FONT_NAMES = "segoeui,helveticaneue,arial,dejavusans,liberationsans,notosans,freesans"


def make_font(size: int, bold: bool = False) -> pygame.font.Font:
    return pygame.font.SysFont(FONT_NAMES, size, bold=bold)


font_huge = make_font(150, True)
font_score = make_font(38, True)font_title = make_font(46, True)
font_big = make_font(32, True)
font_medium = make_font(23, True)
font_body = make_font(20)
font_small = make_font(17, True)
font_tiny = make_font(13)
font_tag = make_font(13, True)

GOLD = (255, 214, 120)
INK = (245, 248, 255)
MUTED = (170, 192, 216)
DARK_INK = (22, 26, 38)
HEADER_H = 84
TABLE_CENTER = (640, 418)
POND_SIZE = (380, 200)
SEATS = {1: (640, 150), 2: (1120, 418), 3: (640, 672), 4: (160, 418)}
CARD_W, CARD_H = 300, 112
PHASE_COLORS = {
    "waiting": (110, 170, 230), "countdown": (255, 190, 90), "playing": (80, 220, 160),
    "question": (255, 214, 120), "steal": (255, 120, 140), "card_select": (190, 130, 255),
    "round_result": (130, 200, 230), "match_over": (255, 214, 120),
}
FISH_SIZE = (300, 230)
FISH_ANCHOR = (191, 131)  # body centre inside the fish sprite

_cache: dict[Any, pygame.Surface] = {}


# ----- small helpers -------------------------------------------------------

def _shade(color: tuple[int, ...], k: float) -> tuple[int, int, int]:
    return tuple(max(0, min(255, int(v * k))) for v in color[:3])  # type: ignore[return-value]


def _mix(a: tuple[int, ...], b: tuple[int, ...], t: float) -> tuple[int, int, int]:
    return tuple(int(a[i] + (b[i] - a[i]) * t) for i in range(3))  # type: ignore[return-value]


def _clamp01(value: float) -> float:
    return max(0.0, min(1.0, value))


def _local_ip() -> str:
    probe = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        probe.connect(("10.255.255.255", 1))
        return probe.getsockname()[0]
    except OSError:
        return "127.0.0.1"
    finally:
        probe.close()


JOIN_URL = f"http://{_local_ip()}:{PORT}"


def clean_text(value: Any) -> str:
    """Drop emoji and symbols that desktop fonts usually draw as empty boxes."""
    return "".join(ch for ch in str(value) if ord(ch) < 0x2190).strip()


def draw_text(text: Any, font: pygame.font.Font, color: tuple[int, int, int], x: int, y: int,
              center: bool = True, shadow: bool = False, anchor: str | None = None) -> pygame.Rect:
    label = clean_text(text)
    surface = font.render(label, True, color)
    rect = surface.get_rect()
    if anchor == "right":
        rect.midright = (x, y)
    elif center:
        rect.center = (x, y)
    else:
        rect.midleft = (x, y)
    if shadow:
        screen.blit(font.render(label, True, (0, 8, 20)), rect.move(2, 3))
    screen.blit(surface, rect)
    return rect


def fit_text(text: Any, font: pygame.font.Font, max_width: int) -> str:
    label = clean_text(text)
    if font.size(label)[0] <= max_width:
        return label
    while label and font.size(label + "...")[0] > max_width:
        label = label[:-1]
    return label.rstrip() + "..."


def wrap_text(text: Any, font: pygame.font.Font, max_width: int, max_lines: int | None = None) -> list[str]:
    lines: list[str] = []
    line = ""
    for word in clean_text(text).split():
        candidate = f"{line} {word}".strip()
        if not line or font.size(candidate)[0] <= max_width:
            line = candidate
        else:
            lines.append(line)
            line = word
    if line:
        lines.append(line)
    if max_lines and len(lines) > max_lines:
        lines = lines[:max_lines]
        lines[-1] = fit_text(lines[-1] + "...", font, max_width)
    return lines


def rounded_gradient(w: int, h: int, top: tuple[int, ...], bottom: tuple[int, ...], radius: int) -> pygame.Surface:
    key = ("grad", w, h, top, bottom, radius)
    surf = _cache.get(key)
    if surf is None:
        surf = pygame.Surface((w, h), pygame.SRCALPHA)
        for y in range(h):
            pygame.draw.line(surf, _mix(top, bottom, y / max(1, h - 1)), (0, y), (w, y))
        mask = pygame.Surface((w, h), pygame.SRCALPHA)
        pygame.draw.rect(mask, (255, 255, 255, 255), (0, 0, w, h), border_radius=radius)
        surf.blit(mask, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
        _cache[key] = surf
    return surf


def draw_shadow(rect: pygame.Rect, radius: int = 22, spread: int = 12, alpha: int = 90,
                offset: tuple[int, int] = (0, 8)) -> None:
    key = ("shadow", rect.w, rect.h, radius, spread, alpha)
    surf = _cache.get(key)
    if surf is None:
        surf = pygame.Surface((rect.w + spread * 2, rect.h + spread * 2), pygame.SRCALPHA)
        for i in range(spread):  # outer (faint) -> inner (dark); each layer overwrites the last
            layer = pygame.Rect(i, i, rect.w + 2 * (spread - i), rect.h + 2 * (spread - i))
            pygame.draw.rect(surf, (0, 0, 0, int(alpha * ((i + 1) / spread) ** 2)), layer,
                             border_radius=radius + spread - i)
        _cache[key] = surf
    screen.blit(surf, (rect.x - spread + offset[0], rect.y - spread + offset[1]))


def get_glow(radius: int, color: tuple[int, int, int], strength: int = 110) -> pygame.Surface:
    key = ("glow", radius, color, strength)
    surf = _cache.get(key)
    if surf is None:
        surf = pygame.Surface((radius * 2, radius * 2), pygame.SRCALPHA)
        for r in range(radius, 0, -2):
            pygame.draw.circle(surf, (*color, int(strength * (1 - r / radius) ** 2)), (radius, radius), r)
        _cache[key] = surf
    return surf


def _alpha_ellipse(target: pygame.Surface, color: tuple[int, int, int, int], rect: pygame.Rect) -> None:
    tmp = pygame.Surface(rect.size, pygame.SRCALPHA)
    pygame.draw.ellipse(tmp, color, tmp.get_rect())
    target.blit(tmp, rect.topleft)


def draw_star(surface: pygame.Surface, cx: float, cy: float, radius: float, color: tuple[int, int, int],
              rot: float = -math.pi / 2, inner: float = 0.45, points: int = 5,
              outline: tuple[int, int, int] | None = None) -> None:
    pts = []
    for i in range(points * 2):
        r = radius if i % 2 == 0 else radius * inner
        a = rot + i * math.pi / points
        pts.append((cx + math.cos(a) * r, cy + math.sin(a) * r))
    pygame.draw.polygon(surface, color, pts)
    if outline:
        pygame.draw.polygon(surface, outline, pts, 3)


def draw_tag(text: Any, color: tuple[int, int, int], x: int, y: int, text_color: tuple[int, int, int] = DARK_INK,
             font: pygame.font.Font | None = None, anchor: str = "center") -> pygame.Rect:
    label = (font or font_tag).render(clean_text(text), True, text_color)
    rect = pygame.Rect(0, 0, label.get_width() + 24, label.get_height() + 10)
    if anchor == "left":
        rect.midleft = (x, y)
    elif anchor == "right":
        rect.midright = (x, y)
    else:
        rect.center = (x, y)
    pygame.draw.rect(screen, color, rect, border_radius=rect.h // 2)
    screen.blit(label, label.get_rect(center=rect.center))
    return rect


def draw_panel(rect: pygame.Rect, accent: tuple[int, int, int] = (214, 177, 100),
               top: tuple[int, int, int] = (36, 42, 70), bottom: tuple[int, int, int] = (17, 21, 40),
               radius: int = 26) -> None:
    draw_shadow(rect, radius, 18, 120, (0, 12))
    screen.blit(rounded_gradient(rect.w, rect.h, top, bottom, radius), rect.topleft)
    pygame.draw.rect(screen, accent, rect, 3, border_radius=radius)
    pygame.draw.line(screen, _mix(accent, (255, 255, 255), .35),
                     (rect.x + radius, rect.y + 5), (rect.right - radius, rect.y + 5), 1)


def draw_timer_bar(rect: pygame.Rect, fraction: float) -> None:
    fraction = _clamp01(fraction)
    pygame.draw.rect(screen, (12, 16, 30), rect, border_radius=rect.h // 2)
    if fraction > 0:
        color = (88, 224, 160) if fraction > .5 else (255, 200, 90) if fraction > .25 else (255, 96, 102)
        fill = pygame.Rect(rect.x, rect.y, max(rect.h, int(rect.w * fraction)), rect.h)
        pygame.draw.rect(screen, color, fill, border_radius=rect.h // 2)


def draw_bell(cx: float, cy: float, size: float, color: tuple[int, int, int], swing: float = 0.0) -> None:
    cx += swing
    pygame.draw.circle(screen, color, (int(cx), int(cy - size * .12)), int(size * .42))
    pygame.draw.polygon(screen, color, [(cx - size * .42, cy - size * .12), (cx + size * .42, cy - size * .12),
                                        (cx + size * .66, cy + size * .34), (cx - size * .66, cy + size * .34)])
    pygame.draw.rect(screen, _shade(color, .8), (cx - size * .72, cy + size * .3, size * 1.44, size * .13),
                     border_radius=int(size * .07))
    pygame.draw.circle(screen, _shade(color, .7), (int(cx), int(cy + size * .5)), int(size * .13))
    pygame.draw.circle(screen, _shade(color, .8), (int(cx), int(cy - size * .6)), int(size * .08))


def draw_crown(x: int, y: int) -> None:
    pts = [(x - 15, y), (x - 17, y - 17), (x - 8, y - 9), (x, y - 22), (x + 8, y - 9), (x + 17, y - 17), (x + 15, y)]
    pygame.draw.polygon(screen, (255, 210, 80), pts)
    pygame.draw.polygon(screen, (160, 108, 20), pts, 2)
    pygame.draw.circle(screen, (255, 90, 110), (x, y - 6), 3)


def draw_check(cx: int, cy: int, color: tuple[int, int, int], size: int = 6) -> None:
    pygame.draw.lines(screen, color, False, [(cx - size, cy), (cx - size // 3, cy + size * 2 // 3),
                                              (cx + size, cy - size * 2 // 3)], 3)


# ----- background ----------------------------------------------------------

_rng = random.Random(7)
BUBBLES = [(_rng.randint(10, WIDTH - 10), _rng.uniform(18, 48), _rng.randint(3, 9), _rng.uniform(0, 6.28))
           for _ in range(26)]
BG_FISH = [(150, 38, 1, 0.0, 0.9), (560, 27, -1, 400.0, 0.7), (700, 33, 1, 800.0, 1.1)]
SEAWEED = [(40, 1.0), (82, .75), (14, .6), (1196, .9), (1238, 1.1), (1266, .7), (350, .6), (935, .7)]


def get_background() -> pygame.Surface:
    surf = _cache.get("bg")
    if surf is not None:
        return surf
    surf = pygame.Surface((WIDTH, HEIGHT))
    for y in range(HEIGHT):
        pygame.draw.line(surf, _mix((14, 58, 96), (5, 20, 42), y / HEIGHT), (0, y), (WIDTH, y))
    surf.blit(get_glow(560, (70, 160, 200), 120), (WIDTH // 2 - 560, -500))
    rays = pygame.Surface((WIDTH, HEIGHT), pygame.SRCALPHA)
    for x0, width, drift in ((150, 70, 160), (420, 110, 120), (700, 80, 190), (930, 120, 140), (1110, 60, 100)):
        pygame.draw.polygon(rays, (170, 225, 255, 14),
                            [(x0, 0), (x0 + width, 0), (x0 + width + drift, HEIGHT * .92), (x0 + drift * .5, HEIGHT * .92)])
    surf.blit(rays, (0, 0))
    pygame.draw.ellipse(surf, (22, 60, 80), (-220, 712, 860, 280))
    pygame.draw.ellipse(surf, (17, 50, 70), (520, 735, 980, 260))
    pygame.draw.ellipse(surf, (30, 76, 94), (260, 770, 760, 170))
    for px, py, pr in ((90, 770, 14), (125, 782, 9), (1150, 772, 16), (1195, 784, 10), (640, 790, 8), (700, 786, 12)):
        pygame.draw.circle(surf, (44, 94, 112), (px, py), pr)
    _cache["bg"] = surf
    return surf


def draw_background(t: float) -> None:
    screen.blit(get_background(), (0, 0))
    for y, speed, direction, offset, scale in BG_FISH:
        span = WIDTH + 240
        if direction > 0:
            x = (offset + t * speed) % span - 120
        else:
            x = WIDTH + 120 - ((offset + t * speed) % span)
        body = pygame.Rect(0, 0, int(56 * scale), int(22 * scale))
        body.center = (int(x), y)
        pygame.draw.ellipse(screen, (20, 78, 108), body)
        tx = body.left if direction > 0 else body.right
        pygame.draw.polygon(screen, (20, 78, 108), [(tx, y), (tx - direction * 20 * scale, y - 11 * scale),
                                                    (tx - direction * 20 * scale, y + 11 * scale)])
    for i, (bx, sc) in enumerate(SEAWEED):
        for blade in range(3):
            base_x = bx + (blade - 1) * 9
            height = (100 + blade * 28) * sc
            pts = []
            for k in range(8):
                f = k / 7
                sway = math.sin(t * 1.4 + i + blade * .8 + f * 2.2) * 16 * f * sc
                pts.append((base_x + sway, HEIGHT + 4 - height * f))
            pygame.draw.lines(screen, (22, 104, 100) if blade % 2 else (30, 128, 112), False, pts, max(3, int(8 * sc)))
    for bx, speed, radius, phase in BUBBLES:
        y = HEIGHT + 20 - ((t * speed + phase * 80) % (HEIGHT + 40))
        x = bx + math.sin(t * .9 + phase) * 10
        pygame.draw.circle(screen, (86, 156, 186), (int(x), int(y)), radius, 1)
        pygame.draw.circle(screen, (150, 210, 230), (int(x - radius * .3), int(y - radius * .3)), max(1, radius // 4))


# ----- table & pond --------------------------------------------------------

def build_table() -> pygame.Surface:
    w, h = 700, 430
    cx, cy = w // 2, h // 2 - 10
    surf = pygame.Surface((w, h), pygame.SRCALPHA)
    for i in range(14):
        grow = 14 - i
        pygame.draw.ellipse(surf, (0, 0, 0, int(70 * ((i + 1) / 14) ** 2)),
                            (cx - 320 - grow, cy - 188 - grow + 24, 640 + 2 * grow, 376 + 2 * grow))
    rim = pygame.Rect(0, 0, 640, 376)
    rim.center = (cx, cy)
    pygame.draw.ellipse(surf, (70, 36, 20), rim)
    top = rim.inflate(-24, -24)
    wood = pygame.Surface(top.size, pygame.SRCALPHA)
    for y in range(top.h):
        k = 1 + .05 * math.sin(y * .21) + .035 * math.sin(y * .071 + 1.3) + .02 * math.sin(y * .9)
        pygame.draw.line(wood, _shade((166, 100, 58), k), (0, y), (top.w, y))
    for sx in range(top.w // 4, top.w, top.w // 4):
        pygame.draw.line(wood, (118, 68, 38), (sx, 0), (sx, top.h), 3)
    mask = pygame.Surface(top.size, pygame.SRCALPHA)
    pygame.draw.ellipse(mask, (255, 255, 255, 255), mask.get_rect())
    wood.blit(mask, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
    surf.blit(wood, top.topleft)
    pygame.draw.ellipse(surf, (238, 186, 128), top, 4)
    pygame.draw.ellipse(surf, (44, 22, 12), rim, 4)
    pygame.draw.arc(surf, (255, 226, 170), top.inflate(-18, -18), 0.5, 2.6, 3)

    pw, ph = POND_SIZE
    pond = pygame.Rect(0, 0, pw, ph)
    pond.center = (cx, cy)
    pygame.draw.ellipse(surf, (236, 204, 150), pond.inflate(30, 30))
    pygame.draw.ellipse(surf, (96, 56, 32), pond.inflate(16, 16))
    water = pygame.Surface((pw, ph), pygame.SRCALPHA)
    for y in range(ph):
        pygame.draw.line(water, _mix((64, 176, 214), (22, 86, 142), y / ph), (0, y), (pw, y))
    water_mask = pygame.Surface((pw, ph), pygame.SRCALPHA)
    pygame.draw.ellipse(water_mask, (255, 255, 255, 255), water_mask.get_rect())
    water.blit(water_mask, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
    surf.blit(water, pond.topleft)
    pygame.draw.ellipse(surf, (150, 220, 245), pond, 3)
    return surf


def draw_table(t: float) -> None:
    table = _cache.get("table")
    if table is None:
        table = _cache["table"] = build_table()
    screen.blit(table, (TABLE_CENTER[0] - table.get_width() // 2, TABLE_CENTER[1] - table.get_height() // 2 + 10))
    cx, cy = TABLE_CENTER
    pw, ph = POND_SIZE
    for i in range(3):
        f = (t * .5 + i / 3) % 1
        rw, rh = int(pw * (.35 + .65 * f)), int(ph * (.35 + .65 * f))
        pygame.draw.ellipse(screen, _mix((130, 210, 240), (30, 110, 160), f), (cx - rw // 2, cy - rh // 2, rw, rh), 2)


# ----- mascots & fish ------------------------------------------------------

def _paint_mascot(surf: pygame.Surface, x: int, y: int, team_id: int) -> None:
    color = TEAM_INFO[team_id]["color"]
    pygame.draw.polygon(surf, color, [(x - 30, y - 13), (x - 43, y - 56), (x - 2, y - 39)])
    pygame.draw.polygon(surf, color, [(x + 30, y - 13), (x + 43, y - 56), (x + 2, y - 39)])
    pygame.draw.polygon(surf, (255, 190, 190), [(x - 28, y - 20), (x - 36, y - 46), (x - 10, y - 36)])
    pygame.draw.polygon(surf, (255, 190, 190), [(x + 28, y - 20), (x + 36, y - 46), (x + 10, y - 36)])
    pygame.draw.circle(surf, color, (x, y), 39)
    pygame.draw.ellipse(surf, (255, 236, 215), (x - 22, y + 5, 44, 27))
    pygame.draw.ellipse(surf, (35, 38, 48), (x - 16, y - 7, 7, 13))
    pygame.draw.ellipse(surf, (35, 38, 48), (x + 9, y - 7, 7, 13))
    pygame.draw.polygon(surf, (237, 111, 133), [(x, y + 8), (x - 5, y + 3), (x + 5, y + 3)])
    pygame.draw.arc(surf, (95, 57, 52), (x - 8, y + 8, 16, 13), math.pi, 2 * math.pi, 2)
    pygame.draw.circle(surf, (255, 164, 165), (x - 25, y + 12), 6)
    pygame.draw.circle(surf, (255, 164, 165), (x + 25, y + 12), 6)
    pygame.draw.circle(surf, (255, 255, 255), (x - 14, y - 8), 2)
    pygame.draw.circle(surf, (255, 255, 255), (x + 11, y - 8), 2)
    for side in (-1, 1):
        pygame.draw.line(surf, (255, 236, 215), (x + side * 27, y + 12), (x + side * 46, y + 7), 2)
        pygame.draw.line(surf, (255, 236, 215), (x + side * 27, y + 17), (x + side * 47, y + 19), 2)
    if team_id == 1:
        pygame.draw.circle(surf, (255, 80, 100), (x - 26, y - 29), 7)
        pygame.draw.circle(surf, (255, 80, 100), (x - 14, y - 29), 7)
        pygame.draw.circle(surf, (255, 225, 90), (x - 20, y - 29), 4)
    elif team_id == 2:
        pygame.draw.arc(surf, (35, 92, 180), (x - 27, y - 57, 54, 34), 0, math.pi, 7)
    elif team_id == 3:
        for dx, dy in ((0, -35), (-9, -28), (9, -28), (0, -20)):
            pygame.draw.circle(surf, (255, 212, 94), (x + 27 + dx, y + dy), 5)
    else:
        pygame.draw.polygon(surf, (255, 220, 80), [(x - 21, y - 34), (x - 27, y - 55), (x - 8, y - 44), (x, y - 61),
                                                   (x + 8, y - 44), (x + 27, y - 55), (x + 21, y - 34)])


MASCOT_ANCHOR = (42, 49)  # head centre inside the scaled mascot sprite


def get_mascot(team_id: int) -> pygame.Surface:
    key = ("mascot", team_id)
    sprite = _cache.get(key)
    if sprite is None:
        canvas = pygame.Surface((220, 220), pygame.SRCALPHA)
        _paint_mascot(canvas, 110, 120, team_id)
        crop = canvas.subsurface(pygame.Rect(50, 50, 120, 120)).copy()
        sprite = pygame.transform.smoothscale(crop, (84, 84))
        _cache[key] = sprite
    return sprite


def build_fish_sprite(fish_type: str, wag: float) -> pygame.Surface:
    base = FISH_RULES[fish_type]["color"]
    dark, light, line = _shade(base, .66), _mix(base, (255, 255, 255), .55), _shade(base, .42)
    bx, by = 410, 265
    canvas = pygame.Surface((760, 480), pygame.SRCALPHA)
    # Fins sit behind the body.
    pygame.draw.polygon(canvas, dark, [(bx - 70, by - 72), (bx - 8, by - 150), (bx + 88, by - 74)])
    pygame.draw.polygon(canvas, dark, [(bx - 34, by + 72), (bx + 14, by + 142), (bx + 74, by + 68)])
    # Tail swings around its base for a swimming wiggle.
    pivot = (bx - 135, by)
    raw = [(bx - 120, by - 16), (bx - 255, by - 96), (bx - 222, by), (bx - 255, by + 96), (bx - 120, by + 16)]
    cos_a, sin_a = math.cos(wag), math.sin(wag)
    tail = [(pivot[0] + (px - pivot[0]) * cos_a - (py - pivot[1]) * sin_a,
             pivot[1] + (px - pivot[0]) * sin_a + (py - pivot[1]) * cos_a) for px, py in raw]
    pygame.draw.polygon(canvas, dark, tail)
    pygame.draw.polygon(canvas, line, tail, 5)
    # Body: shaded layers, scales and markings are painted, then clipped to the body ellipse.
    body = pygame.Surface((760, 480), pygame.SRCALPHA)
    body_rect = pygame.Rect(bx - 155, by - 92, 310, 184)
    pygame.draw.ellipse(body, dark, body_rect)
    pygame.draw.ellipse(body, base, (bx - 155, by - 92, 310, 150))
    pygame.draw.ellipse(body, light, (bx - 135, by + 6, 280, 96))
    scale_color = _shade(base, .86)
    for row in range(3):
        for col in range(5):
            pygame.draw.arc(body, scale_color, (bx - 120 + col * 50 + (row % 2) * 25, by - 52 + row * 36, 46, 42),
                            1.9, 4.4, 4)
    if fish_type == "bomb":
        for sx in (bx - 70, bx - 14, bx + 42):
            pygame.draw.polygon(body, _shade(base, .55), [(sx, by - 96), (sx + 26, by - 96), (sx + 14, by + 96), (sx - 12, by + 96)])
    elif fish_type == "lucky":
        draw_star(body, bx - 26, by + 4, 54, (255, 226, 120), outline=(190, 130, 30))
    _alpha_ellipse(body, (255, 255, 255, 85), pygame.Rect(bx - 105, by - 78, 200, 34))
    mask = pygame.Surface((760, 480), pygame.SRCALPHA)
    pygame.draw.ellipse(mask, (255, 255, 255, 255), body_rect)
    body.blit(mask, (0, 0), special_flags=pygame.BLEND_RGBA_MIN)
    canvas.blit(body, (0, 0))
    pygame.draw.ellipse(canvas, line, body_rect, 6)
    # Face.
    pygame.draw.arc(canvas, line, (bx + 2, by - 72, 96, 144), 1.85, 4.4, 6)
    eye = (bx + 86, by - 24)
    pygame.draw.circle(canvas, (255, 255, 255), eye, 23)
    pygame.draw.circle(canvas, line, eye, 23, 4)
    pygame.draw.circle(canvas, (25, 30, 42), (eye[0] + 5, eye[1] + 1), 13)
    pygame.draw.circle(canvas, (255, 255, 255), (eye[0] + 10, eye[1] - 5), 5)
    pygame.draw.arc(canvas, line, (bx + 104, by - 4, 46, 34), 3.5, 5.9, 5)
    _alpha_ellipse(canvas, (255, 120, 150, 140), pygame.Rect(bx + 70, by + 10, 40, 24))
    # Floating badge above the fish.
    badge = (bx + 96, by - 148)
    if fish_type == "bomb":
        pygame.draw.circle(canvas, (30, 32, 44), badge, 38)
        pygame.draw.circle(canvas, (86, 90, 112), (badge[0] - 12, badge[1] - 12), 9)
        pygame.draw.rect(canvas, (60, 62, 76), (badge[0] - 10, badge[1] - 48, 20, 14), border_radius=4)
        pygame.draw.lines(canvas, (210, 170, 100), False,
                          [(badge[0], badge[1] - 48), (badge[0] + 10, badge[1] - 64), (badge[0] + 26, badge[1] - 62)], 5)
        draw_star(canvas, badge[0] + 30, badge[1] - 64, 17, (255, 214, 90), points=4, inner=.35)
    elif fish_type == "lucky":
        draw_star(canvas, badge[0], badge[1], 48, (255, 255, 255))
        draw_star(canvas, badge[0], badge[1], 42, (255, 214, 90), outline=(190, 130, 30))
        draw_star(canvas, bx + 165, by - 108, 14, (255, 255, 255), points=4, inner=.3)
        draw_star(canvas, bx + 36, by - 176, 12, (255, 255, 255), points=4, inner=.3)
    crop = canvas.subsurface(pygame.Rect(110, 60, 470, 360)).copy()
    return pygame.transform.smoothscale(crop, FISH_SIZE)


def get_fish_sprite(fish_type: str, wag_index: int) -> pygame.Surface:
    wag_index %= 20
    key = ("fish", fish_type, wag_index)
    sprite = _cache.get(key)
    if sprite is None:
        sprite = _cache[key] = build_fish_sprite(fish_type, math.sin(wag_index / 20 * 2 * math.pi) * .30)
    return sprite


def get_small_fish(fish_type: str, size: tuple[int, int], flip: bool = False) -> pygame.Surface:
    key = ("smallfish", fish_type, size, flip)
    sprite = _cache.get(key)
    if sprite is None:
        sprite = pygame.transform.smoothscale(get_fish_sprite(fish_type, 5), size)
        if flip:
            sprite = pygame.transform.flip(sprite, True, False)
        _cache[key] = sprite
    return sprite


# ----- timers --------------------------------------------------------------

_card_total = {"v": 0.0}


def phase_timer() -> tuple[float, float]:
    """Precise (seconds left, total seconds) for the active timed phase."""
    with state_lock:
        now = time.monotonic()
        phase = game["phase"]
        if phase == "countdown":
            return max(0.0, game["phase_until"] - now), 3.0
        if phase == "playing" and game["fish"] is not None:
            return max(0.0, game["fish_expires_at"] - now), FISH_VISIBLE_SECONDS
        if phase == "question":
            return max(0.0, game["question_deadline"] - now), ANSWER_TIME_LIMIT
        if phase == "steal":
            return max(0.0, game["steal_deadline"] - now), STEAL_WINDOW_SECONDS
        if phase == "card_select":
            left = max(0.0, game["card_deadline"] - now)
            _card_total["v"] = max(_card_total["v"], left)
            return left, _card_total["v"]
    _card_total["v"] = 0.0
    return 0.0, 1.0


# ----- team seats ----------------------------------------------------------

def draw_team_card(team_id: int, state: dict[str, Any], t: float) -> None:
    info = TEAM_INFO[team_id]
    ts = state["teams"][team_id]
    phase = state["phase"]
    rect = pygame.Rect(0, 0, CARD_W, CARD_H)
    rect.center = SEATS[team_id]
    absent = not ts["occupied"]
    answering = phase == "question" and state["answer_team"] == team_id
    buzzing = bool(ts["buzzing"])
    winner = phase == "round_result" and state["winner"] == team_id
    tried = phase == "steal" and team_id in state["tried_teams"]
    pulse = (math.sin(t * 6) + 1) / 2

    draw_shadow(rect, 22, 14, 110, (0, 10))
    if absent:
        top, bottom, band = (34, 50, 68), (20, 32, 48), (74, 92, 114)
    else:
        top, bottom, band = _shade(info["dark"], 1.3), _shade(info["dark"], .7), info["color"]
    screen.blit(rounded_gradient(rect.w, rect.h, top, bottom, 22), rect.topleft)
    pygame.draw.rect(screen, band, (rect.x, rect.y, rect.w, 32), border_top_left_radius=22, border_top_right_radius=22)
    draw_text(info["name"], font_small, DARK_INK, rect.centerx, rect.y + 17)

    if answering or buzzing:
        outline, width = _mix(GOLD, (255, 255, 255), pulse * .6), 5
    elif winner:
        outline, width = (110, 255, 170), 5
    else:
        outline, width = (band if not absent else (80, 100, 124)), 2
    pygame.draw.rect(screen, outline, rect, width, border_radius=22)

    mascot = get_mascot(team_id)
    if absent or tried:
        mascot = mascot.copy()
        mascot.set_alpha(90)
    screen.blit(mascot, (rect.x + 52 - MASCOT_ANCHOR[0], rect.y + 74 - MASCOT_ANCHOR[1]))

    if ts["occupied"]:
        draw_text(fit_text(ts["name"], font_tiny, 112), font_tiny, (226, 236, 248), rect.x + 100, rect.y + 54, center=False)
    else:
        draw_text("Chưa có người chơi", font_tiny, (130, 150, 172), rect.x + 100, rect.y + 54, center=False)
    if ts["online"] and ts["ready"]:
        draw_check(rect.x + 106, rect.y + 80, (110, 255, 170), 5)
        draw_text("SẴN SÀNG", font_tag, (110, 255, 170), rect.x + 118, rect.y + 80, center=False)
    elif ts["online"]:
        pygame.draw.circle(screen, (110, 235, 170), (rect.x + 106, rect.y + 80), 5)
        draw_text("ONLINE", font_tag, (190, 240, 214), rect.x + 118, rect.y + 80, center=False)
    elif ts["occupied"]:
        pygame.draw.circle(screen, (255, 176, 110), (rect.x + 106, rect.y + 80), 5)
        draw_text(f"MẤT KẾT NỐI {ts['grace_seconds']}s", font_tag, (255, 196, 150), rect.x + 118, rect.y + 80, center=False)
    else:
        pygame.draw.circle(screen, (110, 128, 150), (rect.x + 106, rect.y + 80), 5)
        draw_text("CÒN TRỐNG", font_tag, (130, 150, 172), rect.x + 118, rect.y + 80, center=False)

    draw_text("ĐIỂM", font_tag, (255, 232, 170), rect.right - 48, rect.y + 52)
    draw_text(state["scores"][team_id], font_score, (255, 255, 255), rect.right - 48, rect.y + 80, shadow=True)

    scores = state["scores"]
    best = max(scores.values())
    if best > 0 and list(scores.values()).count(best) == 1 and scores[team_id] == best:
        draw_crown(rect.right - 26, rect.y + 1)

    tag = None
    if answering:
        tag = ("CƯỚP CÁ · ĐANG TRẢ LỜI" if buzzing else "ĐANG TRẢ LỜI", GOLD)
    elif winner:
        tag = ("THẮNG VÒNG", (110, 255, 170))
    elif tried:
        tag = ("ĐÃ THỬ", (150, 164, 184))
    if tag:
        draw_tag(tag[0], tag[1], rect.centerx, rect.bottom)


# ----- centre of the table -------------------------------------------------

def draw_fish_zone(state: dict[str, Any], timer: tuple[float, float], t: float) -> None:
    cx, cy = TABLE_CENTER
    fish = state["fish"]
    if state["phase"] == "playing" and fish is None:
        dots = "." * (int(t * 2) % 4)
        draw_text("CÁ SẮP XUẤT HIỆN" + dots, font_medium, (225, 242, 255), cx, cy, shadow=True)
        return
    if fish is None or state["phase"] not in ("playing", "question", "steal", "card_select"):
        return
    rules = FISH_RULES[fish["type"]]
    bob = math.sin(t * 2.3) * 6
    drift = math.sin(t * 1.1) * 14
    screen.blit(get_glow(120, rules["color"], 90), (cx + drift - 120, cy + bob - 120))
    sprite = get_fish_sprite(fish["type"], int(t * 18))
    screen.blit(sprite, (cx + drift - FISH_ANCHOR[0], cy + bob - FISH_ANCHOR[1]))
    points = rules["points"]
    draw_tag(f"{rules['label']}   {'+' if points > 0 else ''}{points}", rules["color"], cx, cy + 138,
             text_color=(255, 255, 255), font=font_small)
    if state["phase"] == "playing":
        left, total = timer
        draw_timer_bar(pygame.Rect(cx - 120, cy + 162, 240, 10), left / max(total, .01))


def draw_countdown(state: dict[str, Any], timer: tuple[float, float], t: float) -> None:
    cx, cy = TABLE_CENTER
    left, total = timer
    screen.blit(get_glow(190, (255, 200, 100), 110), (cx - 190, cy - 190))
    pygame.draw.circle(screen, (24, 26, 44), (cx, cy), 118)
    pygame.draw.circle(screen, (70, 60, 50), (cx, cy), 118, 6)
    frac = _clamp01(left / max(total, .01))
    if frac > 0:
        pygame.draw.arc(screen, GOLD, pygame.Rect(cx - 118, cy - 118, 236, 236), math.pi / 2,
                        math.pi / 2 + 2 * math.pi * frac, 10)
    draw_text(max(1, state["remaining_seconds"]), font_huge, (255, 255, 255), cx, cy - 4, shadow=True)
    draw_text("SẴN SÀNG!", font_big, GOLD, cx, cy + 152, shadow=True)


def draw_waiting_panel(state: dict[str, Any], t: float) -> None:
    rect = pygame.Rect(0, 0, 580, 276)
    rect.center = TABLE_CENTER
    draw_panel(rect, (110, 170, 230))
    draw_text("SẢNH CHỜ", font_big, GOLD, rect.centerx, rect.y + 42, shadow=True)
    draw_text("Người chơi mở trình duyệt và truy cập địa chỉ:", font_body, MUTED, rect.centerx, rect.y + 90)
    url_w = font_medium.size(JOIN_URL)[0] + 56
    url_rect = pygame.Rect(0, 0, url_w, 48)
    url_rect.center = (rect.centerx, rect.y + 138)
    pygame.draw.rect(screen, (10, 16, 32), url_rect, border_radius=24)
    pygame.draw.rect(screen, (110, 170, 230), url_rect, 2, border_radius=24)
    draw_text(JOIN_URL, font_medium, GOLD, url_rect.centerx, url_rect.centery)
    online = [item for item in state["teams"].values() if item["online"]]
    ready = sum(1 for item in online if item["ready"])
    draw_text(f"{ready}/{len(online)} đội online đã sẵn sàng  •  cần ít nhất 2 đội", font_small, MUTED,
              rect.centerx, rect.y + 188)
    can_start = len(online) >= 2 and ready == len(online)
    color = _mix((90, 110, 140), (110, 255, 170), (math.sin(t * 4) + 1) / 2) if can_start else (110, 128, 150)
    draw_tag("NHẤN ENTER ĐỂ BẮT ĐẦU", color, rect.centerx, rect.y + 234, font=font_small)


def draw_question_panel(state: dict[str, Any], timer: tuple[float, float]) -> None:
    question = state["question"]
    team_id = state["answer_team"] or 1
    info = TEAM_INFO[team_id]
    left, total = timer
    pw = 600
    q_lines = wrap_text(question["question"], font_medium, pw - 56, max_lines=3)
    col_w = (pw - 56 - 14) // 2
    cells = [(key, wrap_text(val, font_body, col_w - 62, max_lines=2)) for key, val in question["options"].items()]
    rows = (len(cells) + 1) // 2
    row_h = [max(52, 24 * max(len(cells[i][1]) for i in (2 * r, 2 * r + 1) if i < len(cells)) + 22) for r in range(rows)]
    q_h = len(q_lines) * 30
    ph = 46 + 16 + q_h + 16 + sum(row_h) + 10 * (rows - 1) + 20 + 10 + 18
    rect = pygame.Rect(0, 0, pw, ph)
    rect.center = TABLE_CENTER
    draw_panel(rect, info["color"])
    pygame.draw.rect(screen, info["color"], (rect.x, rect.y, pw, 46), border_top_left_radius=26, border_top_right_radius=26)
    draw_text(f"{info['name']} ĐANG TRẢ LỜI", font_medium, DARK_INK, rect.x + 26, rect.y + 23, center=False)
    pygame.draw.circle(screen, (22, 28, 48), (rect.right - 40, rect.y + 23), 20)
    draw_text(state["remaining_seconds"], font_medium, (255, 255, 255), rect.right - 40, rect.y + 23)
    for i, line in enumerate(q_lines):
        draw_text(line, font_medium, (255, 255, 255), rect.x + 28, rect.y + 46 + 16 + 15 + i * 30, center=False)
    y0 = rect.y + 46 + 16 + q_h + 16
    for i, (key, lines) in enumerate(cells):
        r, c = divmod(i, 2)
        cell = pygame.Rect(rect.x + 28 + c * (col_w + 14), y0 + sum(row_h[:r]) + r * 10, col_w, row_h[r])
        pygame.draw.rect(screen, (36, 56, 92), cell, border_radius=14)
        pygame.draw.rect(screen, (110, 160, 215), cell, 2, border_radius=14)
        pygame.draw.circle(screen, info["color"], (cell.x + 28, cell.centery), 16)
        draw_text(key, font_small, DARK_INK, cell.x + 28, cell.centery)
        for j, line in enumerate(lines):
            ly = cell.centery + (j - (len(lines) - 1) / 2) * 24
            draw_text(line, font_body, (226, 238, 252), cell.x + 54, int(ly), center=False)
    draw_timer_bar(pygame.Rect(rect.x + 28, rect.bottom - 28, pw - 56, 10), left / max(total, .01))


def draw_steal_panel(state: dict[str, Any], timer: tuple[float, float], t: float) -> None:
    left, total = timer
    rect = pygame.Rect(0, 0, 580, 272)
    rect.center = TABLE_CENTER
    draw_panel(rect, (255, 120, 140))
    draw_bell(rect.centerx, rect.y + 62, 54, (255, 205, 100), swing=math.sin(t * 14) * 7)
    draw_text("CƠ HỘI CƯỚP CÁ!", font_big, (255, 150, 166), rect.centerx, rect.y + 126, shadow=True)
    draw_text("Các đội còn lại ấn CHUÔNG — đội nhanh nhất được trả lời", font_body, (255, 236, 200),
              rect.centerx, rect.y + 166)
    tried = state["tried_teams"]
    if tried:
        draw_text("Đã thử: " + ", ".join(f"Đội {n}" for n in tried), font_small, MUTED, rect.centerx, rect.y + 196)
    pygame.draw.circle(screen, (22, 28, 48), (rect.right - 44, rect.y + 44), 26)
    draw_text(state["remaining_seconds"], font_medium, (255, 255, 255), rect.right - 44, rect.y + 44)
    draw_timer_bar(pygame.Rect(rect.x + 28, rect.bottom - 34, rect.w - 56, 12), left / max(total, .01))


def draw_card_panel(state: dict[str, Any], timer: tuple[float, float], t: float) -> None:
    left, total = timer
    owner = state["card_owner"] or 1
    rect = pygame.Rect(0, 0, 600, 308)
    rect.center = TABLE_CENTER
    draw_panel(rect, (190, 130, 255))
    draw_text(f"{TEAM_INFO[owner]['name']} CHỌN THẺ MAY MẮN", font_medium, (226, 200, 255), rect.centerx, rect.y + 34, shadow=True)
    pygame.draw.circle(screen, (22, 28, 48), (rect.right - 38, rect.y + 34), 20)
    draw_text(state["remaining_seconds"], font_medium, (255, 255, 255), rect.right - 38, rect.y + 34)
    cards = state["cards_offered"][:3]
    tile_w, gap = 176, 16
    x0 = rect.centerx - (len(cards) * tile_w + (len(cards) - 1) * gap) // 2
    for i, card in enumerate(cards):
        tile = pygame.Rect(x0 + i * (tile_w + gap), rect.y + 66, tile_w, 168)
        lift = int(math.sin(t * 3 + i * 1.7) * 3)
        tile.y += lift
        screen.blit(rounded_gradient(tile.w, tile.h, (116, 88, 176), (50, 38, 90), 18), tile.topleft)
        pygame.draw.rect(screen, (206, 176, 255), tile, 2, border_radius=18)
        pygame.draw.circle(screen, GOLD, (tile.centerx, tile.y + 28), 17)
        draw_text(i + 1, font_small, DARK_INK, tile.centerx, tile.y + 28)
        for j, line in enumerate(wrap_text(card["label"], font_small, tile_w - 24, max_lines=2)):
            draw_text(line, font_small, (255, 236, 180), tile.centerx, tile.y + 66 + j * 22)
        for j, line in enumerate(wrap_text(card["description"], font_tiny, tile_w - 26, max_lines=4)):
            draw_text(line, font_tiny, (228, 218, 250), tile.centerx, tile.y + 112 + j * 17)
    draw_timer_bar(pygame.Rect(rect.x + 28, rect.bottom - 30, rect.w - 56, 10), left / max(total, .01))


def draw_result_panel(state: dict[str, Any]) -> None:
    rect = pygame.Rect(0, 0, 600, 200)
    rect.center = TABLE_CENTER
    winner = state["winner"]
    accent = TEAM_INFO[winner]["color"] if winner else (130, 160, 200)
    draw_panel(rect, accent)
    draw_tag(f"KẾT QUẢ VÒNG {state['round']}", accent, rect.centerx, rect.y + 22)
    text_x = rect.x + 36
    if state["last_fish_type"]:
        sprite = get_small_fish(state["last_fish_type"], (150, 115))
        screen.blit(sprite, (rect.x + 24, rect.centery - 52))
        text_x = rect.x + 196
    lines = wrap_text(state["message"], font_medium, rect.right - 30 - text_x, max_lines=5)
    for i, line in enumerate(lines):
        y = rect.centery + 14 + (i - (len(lines) - 1) / 2) * 30
        draw_text(line, font_medium, (255, 242, 214), text_x, int(y), center=False)


def draw_match_over_panel(state: dict[str, Any], t: float) -> None:
    rect = pygame.Rect(0, 0, 620, 368)
    rect.center = TABLE_CENTER
    draw_panel(rect, GOLD)
    draw_text("KẾT THÚC TRẬN ĐẤU", font_big, GOLD, rect.centerx, rect.y + 36, shadow=True)
    headline = wrap_text(state["message"], font_small, rect.w - 60, max_lines=2)
    for i, line in enumerate(headline):
        draw_text(line, font_small, (255, 242, 214), rect.centerx, rect.y + 76 + i * 22)
    ranking = sorted(state["scores"].items(), key=lambda pair: (-pair[1], pair[0]))
    best = max(1, ranking[0][1])
    medal_colors = [(255, 208, 80), (200, 210, 224), (205, 135, 80), (120, 140, 164)]
    rank = 0
    previous = None
    for i, (team_id, score) in enumerate(ranking):
        if score != previous:
            rank = i
            previous = score
        row_y = rect.y + 130 + i * 52
        info = TEAM_INFO[team_id]
        pygame.draw.circle(screen, medal_colors[min(rank, 3)], (rect.x + 44, row_y + 20), 18)
        draw_text(rank + 1, font_small, DARK_INK, rect.x + 44, row_y + 20)
        draw_text(info["name"], font_small, (255, 255, 255), rect.x + 76, row_y + 20, center=False)
        bar = pygame.Rect(rect.x + 262, row_y + 8, 270, 24)
        pygame.draw.rect(screen, (14, 18, 34), bar, border_radius=12)
        fill = pygame.Rect(bar.x, bar.y, max(24, int(bar.w * score / best)), bar.h)
        pygame.draw.rect(screen, info["color"], fill, border_radius=12)
        draw_text(score, font_medium, (255, 255, 255), rect.right - 40, row_y + 20, shadow=True)
    draw_text("ENTER: chơi lại   •   R: về sảnh chờ", font_tiny, MUTED, rect.centerx, rect.bottom - 18)


# ----- header / footer -----------------------------------------------------

PHASE_NAMES = {
    "waiting": "PHÒNG CHỜ", "countdown": "CHUẨN BỊ", "playing": "ĐANG CHƠI", "question": "TRẢ LỜI CÂU HỎI",
    "steal": "CƯỚP CÁ", "card_select": "THẺ MAY MẮN", "round_result": "KẾT QUẢ VÒNG", "match_over": "KẾT THÚC",
}


def phase_label(state: dict[str, Any]) -> str:
    return PHASE_NAMES.get(state["phase"], "CAT FISH")


def draw_header(state: dict[str, Any]) -> None:
    screen.blit(rounded_gradient(WIDTH, HEADER_H, (16, 44, 74), (7, 20, 36), 0), (0, 0))
    pygame.draw.line(screen, (60, 120, 150), (0, HEADER_H - 4), (WIDTH, HEADER_H - 4), 1)
    pygame.draw.line(screen, (106, 187, 213), (0, HEADER_H - 1), (WIDTH, HEADER_H - 1), 2)
    title = draw_text("CAT FISH GAME", font_title, (255, 222, 147), WIDTH // 2, 32, shadow=True)
    draw_text("4 ĐỘI  •  1 BÀN CHƠI  •  AI NHANH HƠN?", font_tiny, (186, 214, 232), WIDTH // 2, 65)
    left_fish = get_small_fish("normal", (62, 48))
    screen.blit(left_fish, (title.left - 82, 10))
    screen.blit(get_small_fish("lucky", (62, 48), flip=True), (title.right + 20, 10))

    draw_tag(phase_label(state), PHASE_COLORS.get(state["phase"], GOLD), 24, 28, font=font_small, anchor="left")
    draw_text(f"ONLINE {state['online_count']}/4", font_tag, (184, 232, 206), 28, 62, center=False)

    draw_text(f"VÒNG {state['round']}/{MAX_ROUNDS}", font_small, (255, 226, 166), WIDTH - 24, 28, anchor="right")
    for i in range(MAX_ROUNDS):
        x = WIDTH - 24 - (MAX_ROUNDS - 1 - i) * 17 - 5
        if i < state["round"]:
            pygame.draw.circle(screen, GOLD, (x, 62), 5)
        else:
            pygame.draw.circle(screen, (74, 100, 126), (x, 62), 5, 2)


def draw_message_strip(state: dict[str, Any]) -> None:
    rect = pygame.Rect(0, 0, 900, 40)
    rect.center = (WIDTH // 2, 752)
    draw_shadow(rect, 20, 10, 90, (0, 5))
    screen.blit(rounded_gradient(rect.w, rect.h, (16, 40, 66), (8, 22, 40), 20), rect.topleft)
    pygame.draw.rect(screen, (106, 187, 213), rect, 2, border_radius=20)
    pygame.draw.circle(screen, PHASE_COLORS.get(state["phase"], GOLD), (rect.x + 24, rect.centery), 6)
    draw_text(fit_text(state["message"], font_small, rect.w - 80), font_small, (255, 231, 185), rect.centerx + 8, rect.centery)


def draw_game() -> None:
    t = pygame.time.get_ticks() / 1000.0
    state = get_game_state()
    timer = phase_timer()
    phase = state["phase"]
    draw_background(t)
    draw_table(t)
    draw_fish_zone(state, timer, t)
    for team_id in SEATS:
        draw_team_card(team_id, state, t)
    if phase == "waiting":
        draw_waiting_panel(state, t)
    elif phase == "countdown":
        draw_countdown(state, timer, t)
    elif phase == "question" and state["question"]:
        draw_question_panel(state, timer)
    elif phase == "steal":
        draw_steal_panel(state, timer, t)
    elif phase == "card_select":
        draw_card_panel(state, timer, t)
    elif phase == "round_result":
        draw_result_panel(state)
    elif phase == "match_over":
        draw_match_over_panel(state, t)
    draw_header(state)
    draw_message_strip(state)
    draw_text("ENTER: bắt đầu / chơi lại   •   R: về sảnh chờ   •   F11: toàn màn hình   •   ESC: thoát",
              font_tiny, (120, 148, 176), WIDTH // 2, HEIGHT - 14)
    pygame.display.flip()


def reset_to_lobby() -> None:
    with state_lock:
        game.update({
            "phase": "waiting", "fish": None, "fish_expires_at": 0.0,
            "winner": None, "answer_team": None, "tried_teams": set(),
            "question": None, "question_deadline": 0.0, "steal_deadline": 0.0,
            "cards_offered": [], "card_owner": None, "card_deadline": 0.0,
            "buzz_team": None, "buzz_until": 0.0,
            "round": 0, "scores": {team_id: 0 for team_id in TEAM_INFO},
            "message": "CHỌN ĐỘI, SẴN SÀNG VÀ CHỜ HOST BẮT ĐẦU!",
            "phase_until": 0.0, "next_fish_at": 0.0, "last_fish_type": None,
            "used_question_ids": set(),
        })
        for item in teams.values():
            item["ready"] = False
    broadcast_state()


def start_server() -> None:
    socketio.run(app, host=HOST, port=PORT, debug=False, use_reloader=False,
                 allow_unsafe_werkzeug=True)

def main() -> None:
    server_thread = threading.Thread(target=start_server, name="catfish-web-server", daemon=True)
    server_thread.start()
    print(f"CAT FISH server running at http://127.0.0.1:{PORT}")
    print(f"Players on the same Wi-Fi can open {JOIN_URL}")
    print("Host controls: ENTER = start/replay, R = reset lobby, F11 = fullscreen, ESC = quit")

    running = True
    last_emit = 0.0
    while running:
        for event in pygame.event.get():
            if event.type == pygame.QUIT:
                running = False
            elif event.type == pygame.KEYDOWN:
                if event.key == pygame.K_ESCAPE:
                    running = False
                elif event.key in (pygame.K_RETURN, pygame.K_KP_ENTER):
                    with state_lock:
                        if game["phase"] in ("waiting", "match_over"):
                            ok, message = _start_match_locked()
                            game["message"] = message
                        else:
                            ok, message = False, "TRẬN ĐẤU ĐANG DIỄN RA."
                    if not ok:
                        print(message)
                    broadcast_state()
                elif event.key == pygame.K_r:
                    reset_to_lobby()
                elif event.key == pygame.K_F11:
                    pygame.display.toggle_fullscreen()

        now = time.monotonic()
        changed = update_game(now)
        # Broadcast state changes immediately and periodically for browser timers.
        if changed or now - last_emit >= 0.25:
            broadcast_state()
            last_emit = now
        draw_game()
        clock.tick(60)

    pygame.quit()


if __name__ == "__main__":
    main()