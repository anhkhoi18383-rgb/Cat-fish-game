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
screen = pygame.display.set_mode((WIDTH, HEIGHT))
clock = pygame.time.Clock()

font_title = pygame.font.SysFont("arial", 40, bold=True)
font_big = pygame.font.SysFont("arial", 27, bold=True)
font_medium = pygame.font.SysFont("arial", 20, bold=True)
font_small = pygame.font.SysFont("arial", 15)
font_tiny = pygame.font.SysFont("arial", 12)


def draw_text(text: Any, font: pygame.font.Font, color: tuple[int, int, int], x: int, y: int,
              center: bool = True) -> None:
    surface = font.render(str(text), True, color)
    rect = surface.get_rect()
    rect.center = (x, y) if center else rect.topleft
    if not center:
        rect.topleft = (x, y)
    screen.blit(surface, rect)


def rounded_rect(rect: pygame.Rect, color: tuple[int, int, int], radius: int = 18,
                 outline: tuple[int, int, int] | None = None, width: int = 2) -> None:
    pygame.draw.rect(screen, color, rect, border_radius=radius)
    if outline:
        pygame.draw.rect(screen, outline, rect, width, border_radius=radius)


def draw_background() -> None:
    # Deep-ocean gradient with soft bubbles; the wooden table remains the arena focal point.
    for y in range(HEIGHT):
        ratio = y / max(1, HEIGHT)
        color = (int(12 + ratio * 12), int(38 + ratio * 24), int(65 + ratio * 28))
        pygame.draw.line(screen, color, (0, y), (WIDTH, y))
    tick = pygame.time.get_ticks() // 35
    for i in range(22):
        x = (i * 173 + 37) % WIDTH
        y = (i * 97 + tick * (1 + i % 2)) % HEIGHT
        radius = 2 + (i % 4)
        pygame.draw.circle(screen, (71, 133, 164), (x, y), radius, 1)
    pygame.draw.ellipse(screen, (24, 77, 103), (-180, 670, 520, 210), 2)
    pygame.draw.ellipse(screen, (24, 77, 103), (830, 700, 620, 190), 2)


def draw_mascot(x: int, y: int, team_id: int) -> None:
    info = TEAM_INFO[team_id]
    color = info["color"]
    pygame.draw.ellipse(screen, (10, 10, 12), (x - 39, y + 29, 78, 18))
    pygame.draw.polygon(screen, color, [(x - 30, y - 13), (x - 43, y - 56), (x - 2, y - 39)])
    pygame.draw.polygon(screen, color, [(x + 30, y - 13), (x + 43, y - 56), (x + 2, y - 39)])
    pygame.draw.circle(screen, color, (x, y), 39)
    pygame.draw.ellipse(screen, (255, 236, 215), (x - 22, y + 5, 44, 27))
    pygame.draw.ellipse(screen, (35, 38, 48), (x - 16, y - 7, 7, 13))
    pygame.draw.ellipse(screen, (35, 38, 48), (x + 9, y - 7, 7, 13))
    pygame.draw.polygon(screen, (237, 111, 133), [(x, y + 8), (x - 5, y + 3), (x + 5, y + 3)])
    pygame.draw.arc(screen, (95, 57, 52), (x - 8, y + 8, 16, 13), 0, math.pi, 2)
    # Bright cheeks, eye highlights and whiskers make each team mascot easier to read.
    pygame.draw.circle(screen, (255, 164, 165), (x - 25, y + 12), 6)
    pygame.draw.circle(screen, (255, 164, 165), (x + 25, y + 12), 6)
    pygame.draw.circle(screen, (255, 255, 255), (x - 14, y - 8), 2)
    pygame.draw.circle(screen, (255, 255, 255), (x + 11, y - 8), 2)
    for side in (-1, 1):
        pygame.draw.line(screen, (255, 236, 215), (x + side * 27, y + 12), (x + side * 46, y + 7), 2)
        pygame.draw.line(screen, (255, 236, 215), (x + side * 27, y + 17), (x + side * 47, y + 19), 2)
    # Team-specific accessory.
    if team_id == 1:
        pygame.draw.circle(screen, (255, 80, 100), (x - 26, y - 29), 7)
        pygame.draw.circle(screen, (255, 80, 100), (x - 14, y - 29), 7)
        pygame.draw.circle(screen, (255, 225, 90), (x - 20, y - 29), 4)
    elif team_id == 2:
        pygame.draw.arc(screen, (35, 92, 180), (x - 27, y - 57, 54, 34), 0, math.pi, 7)
    elif team_id == 3:
        for dx, dy in ((0, -35), (-9, -28), (9, -28), (0, -20)):
            pygame.draw.circle(screen, (255, 212, 94), (x + 27 + dx, y + dy), 5)
    else:
        pygame.draw.polygon(screen, (255, 220, 80), [(x - 21, y - 34), (x - 27, y - 55),
                            (x - 8, y - 44), (x, y - 61), (x + 8, y - 44),
                            (x + 27, y - 55), (x + 21, y - 34)])


def draw_team_card(team_id: int, cx: int, cy: int, state: dict[str, Any]) -> None:
    info = TEAM_INFO[team_id]
    team_state = state["teams"][team_id]
    card = pygame.Rect(cx - 115, cy - 42, 230, 116)
    is_buzzing = team_state["buzzing"]
    shadow = card.move(0, 7)
    pygame.draw.rect(screen, (7, 19, 31), shadow, border_radius=22)
    rounded_rect(card, info["dark"], 22, (255, 230, 151) if is_buzzing else info["color"], 5 if is_buzzing else 2)
    draw_mascot(cx, cy - 88, team_id)
    draw_text(info["name"], font_medium, (255, 255, 255), cx, cy - 16)
    online_text = "ONLINE" if team_state["online"] else ("ĐANG KẾT NỐI LẠI" if team_state["occupied"] else "OFFLINE")
    online_color = (114, 255, 167) if team_state["online"] else (255, 177, 177)
    draw_text(online_text, font_small, online_color, cx, cy + 10)
    name = team_state["name"]
    draw_text(name[:18], font_tiny, (220, 231, 242), cx, cy + 31)
    draw_text(f"ĐIỂM  {state['scores'][team_id]}", font_medium, (255, 224, 148), cx, cy + 55)
    if team_state["ready"]:
        pygame.draw.circle(screen, (81, 235, 153), (card.right - 17, card.top + 17), 7)
    if is_buzzing:
        draw_text("ƯU TIÊN!", font_tiny, (255, 238, 145), cx, cy - 60)


def draw_table() -> None:
    pygame.draw.ellipse(screen, (8, 9, 13), (371, 255, 538, 380))
    pygame.draw.ellipse(screen, (93, 49, 29), (358, 235, 538, 380))
    pygame.draw.ellipse(screen, (155, 91, 53), (380, 251, 494, 346))
    pygame.draw.ellipse(screen, (211, 158, 103), (402, 269, 450, 310), 4)
    pygame.draw.ellipse(screen, (244, 198, 142), (428, 294, 398, 260), 2)


def draw_fish(fish: dict[str, Any] | None) -> None:
    if fish is None:
        draw_text("FISH ZONE", font_big, (89, 47, 25), WIDTH // 2, HEIGHT // 2)
        return
    fish_type = fish["type"]
    rules = FISH_RULES[fish_type]
    x, y = WIDTH // 2, HEIGHT // 2
    wobble = math.sin(pygame.time.get_ticks() / 130) * 7
    y = int(y + wobble)
    color = rules["color"]
    for radius in (65, 53):
        pygame.draw.circle(screen, color, (x, y), radius, 3)
    pygame.draw.ellipse(screen, (92, 54, 31), (x - 39, y + 25, 80, 16))
    pygame.draw.polygon(screen, color, [(x - 33, y), (x - 66, y - 25), (x - 66, y + 25)])
    pygame.draw.ellipse(screen, color, (x - 42, y - 27, 86, 54))
    pygame.draw.ellipse(screen, (255, 255, 255), (x - 26, y - 19, 35, 10))
    # Extra fins, gills and scale marks give the fish a clearer, friendlier silhouette.
    pygame.draw.polygon(screen, tuple(max(0, c - 12) for c in color), [(x - 5, y - 24), (x + 7, y - 47), (x + 24, y - 23)])
    pygame.draw.polygon(screen, tuple(max(0, c - 18) for c in color), [(x - 7, y + 22), (x + 10, y + 43), (x + 23, y + 20)])
    pygame.draw.circle(screen, (27, 35, 45), (x + 24, y - 7), 6)
    pygame.draw.circle(screen, (255, 255, 255), (x + 26, y - 9), 2)
    pygame.draw.arc(screen, (255, 255, 255), (x + 28, y + 1, 11, 8), 0.2, 2.4, 2)
    pygame.draw.arc(screen, tuple(max(0, c - 25) for c in color), (x - 12, y - 17, 25, 35), -1.1, 1.1, 2)
    pygame.draw.arc(screen, tuple(max(0, c - 25) for c in color), (x + 3, y - 16, 25, 34), -1.1, 1.1, 2)
    if fish_type == "lucky":
        pygame.draw.circle(screen, (255, 245, 255), (x, y - 65), 22, 3)
        draw_text("★", font_title, (255, 255, 255), x, y - 65)
    elif fish_type == "bomb":
        pygame.draw.circle(screen, (255, 255, 255), (x, y - 65), 19)
        draw_text("!", font_big, (205, 30, 37), x, y - 65)
    draw_text(rules["label"], font_small, (255, 255, 255), x, y + 78)



def draw_center_prompt(state: dict[str, Any]) -> None:
    phase = state["phase"]
    if phase not in ("question", "steal", "card_select"):
        return
    panel = pygame.Rect(365, 285, 550, 235)
    rounded_rect(panel, (27, 25, 39), 20, (214, 177, 100), 3)
    if phase == "question" and state.get("question"):
        q = state["question"]["question"]
        draw_text(f"ĐỘI {state['answer_team']} ĐANG TRẢ LỜI  •  CÒN {state['remaining_seconds']}s", font_small,
                  (255, 218, 127), WIDTH // 2, 310)
        words = q.split()
        lines, line = [], ""
        for word in words:
            candidate = (line + " " + word).strip()
            if len(candidate) > 57:
                lines.append(line); line = word
            else:
                line = candidate
        if line: lines.append(line)
        for i, text in enumerate(lines[:3]):
            draw_text(text, font_medium, (255, 255, 255), WIDTH // 2, 350 + i * 27)
        for i, (key, value) in enumerate(state["question"]["options"].items()):
            draw_text(f"{key}. {value}"[:58], font_small, (203, 223, 245), WIDTH // 2, 440 + i * 19)
    elif phase == "steal":
        draw_text("🔔 CỬA SỔ CƯỚP CÁ", font_big, (255, 135, 151), WIDTH // 2, 350)
        draw_text(f"CÁC ĐỘI CÒN LẠI ẤN CHUÔNG TRONG {state['remaining_seconds']} GIÂY", font_medium,
                  (255, 236, 196), WIDTH // 2, 400)
        draw_text("ĐỘI ẤN CHUÔNG ĐẦU TIÊN SẼ ĐƯỢC TRẢ LỜI", font_small, (218, 229, 245), WIDTH // 2, 443)
    else:
        draw_text("🍀 ĐỘI ĐANG CHỌN THẺ MAY MẮN", font_big, (218, 181, 255), WIDTH // 2, 325)
        for i, card in enumerate(state.get("cards_offered", [])):
            draw_text(f"{i+1}. {card['label']}", font_medium, (255, 235, 177), WIDTH // 2, 370 + i * 38)
        draw_text(f"CHỜ ĐỘI {state['card_owner']} CHỌN · {state['remaining_seconds']}s", font_small,
                  (221, 213, 244), WIDTH // 2, 493)


def phase_label(state: dict[str, Any]) -> str:
    return {
        "waiting": "PHÒNG CHỜ",
        "countdown": "CHUẨN BỊ",
        "playing": "ĐANG CHƠI",
        "question": "TRẢ LỜI CÂU HỎI",
        "steal": "CƯỚP CÁ",
        "card_select": "THẺ MAY MẮN",
        "round_result": "KẾT QUẢ VÒNG",
        "match_over": "KẾT THÚC",
    }.get(state["phase"], "CAT FISH")


def draw_game() -> None:
    state = get_game_state()
    draw_background()
    # Header.
    pygame.draw.rect(screen, (9, 25, 43), (0, 0, WIDTH, 100))
    pygame.draw.line(screen, (106, 187, 213), (0, 99), (WIDTH, 99), 2)
    draw_text("CAT FISH GAME", font_title, (255, 222, 147), WIDTH // 2, 35)
    draw_text("🐱  4 ĐỘI  •  1 BÀN CHƠI  •  AI NHANH HƠN?  🐟", font_small, (204, 229, 241), WIDTH // 2, 76)

    draw_table()
    draw_team_card(1, WIDTH // 2, 188, state)
    draw_team_card(2, 1020, 405, state)
    draw_team_card(3, WIDTH // 2, 625, state)
    draw_team_card(4, 260, 405, state)
    draw_fish(state["fish"])
    draw_center_prompt(state)

    # Central round and phase information.
    rounded_rect(pygame.Rect(500, 515, 280, 53), (34, 27, 25), 14, (237, 190, 112), 2)
    draw_text(f"{phase_label(state)}  •  VÒNG {state['round']}/{MAX_ROUNDS}", font_small,
              (255, 226, 166), WIDTH // 2, 542)

    # Bottom message strip.
    rounded_rect(pygame.Rect(235, 718, 810, 42), (11, 28, 45), 13, (106, 187, 213), 2)
    message = state["message"]
    if len(message) > 76:
        message = message[:73] + "..."
    draw_text(message, font_small, (255, 231, 185), WIDTH // 2, 739)

    # Host controls and online count.
    draw_text(f"ONLINE: {state['online_count']}/4", font_tiny, (184, 232, 206), 18, 112, center=False)
    draw_text("ENTER: BẮT ĐẦU / CHƠI LẠI     R: VỀ PHÒNG CHỜ     ESC: THOÁT",
              font_tiny, (191, 202, 216), WIDTH // 2, HEIGHT - 8)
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
    print("Players on the same Wi-Fi can open http://<HOST-LAN-IP>:" + str(PORT))
    print("Host controls: ENTER = start/replay, R = reset lobby, ESC = quit")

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
