#!/usr/bin/env python3
"""Serial fresh build of the DyadicRank family for PR #182.

Builds the archived sources under the scratch directory S into the fresh
output directory S/out, one Lean process at a time and one thread each:
lean -M24576 -DElab.async=false --trust=0 -DwarningAsError=true -R . -o OUT.
Read S/order.txt as the serial order of Section "Reproduction and
evidence"; AGGREGATE and AUDIT name the umbrella and the audit file.

A module is rebuilt unless its Merkle trace (its own source hash joined
with the traces of its family imports) matches the recorded one and its
olean exists. Dependents of a failed or rebuilt module are rebuilt or
skipped. The shared build lock is held for the whole pass. A new launch
waits while MemAvailable is below 16 GiB, while more than --max-lean-others
Lean processes of other lanes run on the host (default zero), and stops
below the disk floor. During a
compile a watchdog kills the lane's own Lean process when the anonymous
memory of the lane's cgroup exceeds --anon-limit-gib, below the group kill
of a 12 GiB lane; the module is then recorded as killed. Nothing outside S
is written except the lock file.

Usage: build_serial.py --scratch S [--packages PKGS] [--lean LEAN]
       [--lock LOCK] [--order FILE] [--pass-limit N] [--disk-floor BYTES]
       [--memory-floor BYTES] [--max-lean-others N] [--anon-limit-gib G]
       [--module-timeout SECONDS] [--only LIST] [--dry-run]
"""
import argparse
import fcntl
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time

FAMILY = "MathProofs.DyadicRank"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def module_file(name):
    if name == "AGGREGATE":
        return "MathProofs/DyadicRank.lean"
    if name == "AUDIT":
        return "DyadicRankAudit.lean"
    return "MathProofs/DyadicRank/" + name + ".lean"


def family_imports(name):
    deps = []
    with open(os.path.join(LEAN_SRC, module_file(name))) as handle:
        for line in handle:
            m = re.match(r"import " + FAMILY + r"\.(\w+)$", line.rstrip("\n"))
            if m:
                deps.append(m.group(1))
    return deps


def available():
    """MemAvailable in bytes."""
    with open("/proc/meminfo") as handle:
        for line in handle:
            if line.startswith("MemAvailable"):
                return int(line.split()[1]) * 1024
    raise RuntimeError("no MemAvailable")


def my_cgroup():
    with open("/proc/self/cgroup") as handle:
        return handle.read().strip().split("\n")[0].split(":", 2)[2]


def other_lean_processes():
    """Pids of Lean processes outside this lane's cgroup."""
    mine = my_cgroup()
    pids = []
    for comm in glob.glob("/proc/[0-9]*/comm"):
        try:
            with open(comm) as handle:
                if handle.read().strip() != "lean":
                    continue
            with open(comm.replace("/comm", "/cgroup")) as handle:
                if handle.read().strip().split("\n")[0].split(":", 2)[2] == mine:
                    continue
        except OSError:
            continue
        pids.append(int(comm.split("/")[2]))
    return pids


def lane_anon():
    """Anonymous resident memory of this lane's cgroup in bytes."""
    path = os.path.join("/sys/fs/cgroup" + my_cgroup(), "memory.stat")
    with open(path) as handle:
        for line in handle:
            if line.startswith("anon "):
                return int(line.split()[1])
    return 0


class Watchdog(threading.Thread):
    """Kills the lane's own Lean child above the anonymous memory limit."""

    def __init__(self, pid, limit):
        super().__init__(daemon=True)
        self.pid, self.limit = pid, limit
        self.peak = 0
        self.killed = False
        self.stop = threading.Event()

    def run(self):
        while not self.stop.wait(0.25):
            anon = lane_anon()
            self.peak = max(self.peak, anon)
            if anon > self.limit:
                self.killed = True
                try:
                    os.killpg(self.pid, 9)
                except OSError:
                    pass
                return


def load_state():
    if os.path.exists(STATE):
        with open(STATE) as handle:
            return json.load(handle)
    return {}


def save_state(state):
    tmp = STATE + ".tmp"
    with open(tmp, "w") as handle:
        json.dump(state, handle, indent=0, sort_keys=True)
    os.replace(tmp, STATE)


def trace(name, state, cache):
    if name in cache:
        return cache[name]
    path = os.path.join(LEAN_SRC, module_file(name))
    with open(path, "rb") as handle:
        own = sha(handle.read())
    deps = [] if name == "AUDIT" else family_imports(name)
    if name == "AUDIT":
        deps = ["AGGREGATE"]
    h = hashlib.sha256()
    h.update(own.encode())
    for d in deps:
        h.update(b"\n")
        h.update(trace(d, state, cache).encode())
    cache[name] = h.hexdigest()
    return cache[name]


def olean_path(name):
    if name == "AGGREGATE":
        return os.path.join(OUT, "MathProofs/DyadicRank.olean")
    return os.path.join(OUT, "MathProofs/DyadicRank", name + ".olean")


def deps_ok(name, state, cache):
    if name == "AUDIT":
        return up_to_date("AGGREGATE", state, cache)
    return all(up_to_date(d, state, cache) for d in family_imports(name))


def up_to_date(name, state, cache):
    rec = state.get(name)
    if not rec or rec.get("status") != "ok":
        return False
    if name != "AUDIT" and not os.path.exists(olean_path(name)):
        return False
    return rec.get("trace") == trace(name, state, cache)


def compile_one(name, state, cache, args):
    rel = module_file(name)
    os.makedirs(os.path.dirname(os.path.join(OUT, rel)), exist_ok=True)
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = OUT
    for pkg in sorted(os.listdir(PKGS)):
        lib = os.path.join(PKGS, pkg, ".lake/build/lib/lean")
        if os.path.isdir(lib):
            env["LEAN_PATH"] += ":" + lib
    cmd = [LEAN, "-M24576", "-DElab.async=false", "--trust=0",
           "-DwarningAsError=true"]
    if name != "AUDIT":
        cmd += ["-R", ".", "-o", olean_path(name)]
    cmd += [rel]
    log = os.path.join(LOGS, name + ".log")
    timef = os.path.join(LOGS, name + ".time")
    started = time.time()
    timed_out = False
    with open(log, "wb") as out:
        out.write((" ".join(cmd) + "\n").encode())
        out.flush()
        # The timer forks Lean. Stop both together so a timeout or memory
        # stop cannot leave Lean writing an olean during the next compile.
        tm = subprocess.Popen(
            ["/usr/bin/time", "-q", "-f", "%e %M", "-o", timef] + cmd,
            cwd=LEAN_SRC, env=env, stdout=out, stderr=subprocess.STDOUT,
            start_new_session=True)
        watchdog = Watchdog(tm.pid, int(args.anon_limit_gib * 1024 ** 3))
        watchdog.start()
        try:
            tm.wait(timeout=args.module_timeout or None)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(tm.pid, 9)
            except OSError:
                pass
            tm.wait()
        watchdog.stop.set()
        watchdog.join()
    elapsed, rss = "", ""
    if os.path.exists(timef):
        with open(timef) as handle:
            parts = handle.read().split()
        if len(parts) >= 2:
            elapsed, rss = parts[0], parts[1]
    code = tm.returncode
    status = "ok" if code == 0 else ("killed" if watchdog.killed else
                                      ("timeout" if timed_out else "fail"))
    if status != "ok" and name != "AUDIT":
        if os.path.exists(olean_path(name)):
            os.remove(olean_path(name))
    with open(log, "rb") as handle:
        data = handle.read()
    state[name] = {"status": status, "trace": trace(name, state, cache),
                   "exit": code, "time": elapsed, "rss_kb": rss,
                   "wall": round(time.time() - started, 1),
                   "anon_peak_kb": watchdog.peak // 1024,
                   "source": sha(open(os.path.join(LEAN_SRC, rel), "rb").read()),
                   "log": sha(data), "log_bytes": len(data)}
    return state[name]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pass-limit", type=int, default=0)
    ap.add_argument("--disk-floor", type=int, default=95 * 1024 ** 3)
    ap.add_argument("--only", default="", help="comma list; default all")
    ap.add_argument("--scratch", required=True)
    ap.add_argument("--packages", default=os.path.expanduser(
        "~/projects/math/math-proofs/worktrees/math-verify-293/lean/.lake/packages"))
    ap.add_argument("--lean", default=os.path.expanduser(
        "~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"))
    ap.add_argument("--lock", default=os.path.expanduser(
        "~/projects/math/math-proofs/.git/lean-build.lock"))
    ap.add_argument("--order", default=None)
    ap.add_argument("--memory-floor", type=int, default=16 * 1024 ** 3)
    ap.add_argument("--max-lean-others", type=int, choices=(0, 1), default=0,
                    help="wait while more Lean processes of other lanes run")
    ap.add_argument("--anon-limit-gib", type=float, default=10.5)
    ap.add_argument("--module-timeout", type=int, default=0,
                    help="wall-clock limit per compile in seconds; 0 is none")
    ap.add_argument("--dry-run", action="store_true",
                    help="classify the order without compiling or locking")
    args = ap.parse_args()
    global S, LEAN_SRC, OUT, LOGS, STATE, PKGS, LOCK, LEAN, MEMORY_FLOOR
    S = os.path.abspath(args.scratch)
    LEAN_SRC = os.path.join(S, "lean")
    OUT = os.path.join(S, "out")
    LOGS = os.path.join(S, "logs")
    STATE = os.path.join(S, "state.json")
    PKGS, LOCK, LEAN = args.packages, args.lock, args.lean
    MEMORY_FLOOR = args.memory_floor
    os.makedirs(LOGS, exist_ok=True)
    with open(args.order or os.path.join(S, "order.txt")) as handle:
        order = [l.strip() for l in handle if l.strip()]
    only = set(x for x in args.only.split(",") if x)
    cache = {}
    if args.dry_run:
        state = load_state()
        counts = {"ok": 0, "fail": 0, "skip": 0, "fresh": 0}
        pending = []
        for name in order:
            if only and name not in only:
                continue
            if not deps_ok(name, state, cache):
                counts["skip"] += 1
                pending.append(name)
            elif up_to_date(name, state, cache):
                counts["ok"] += 1
            else:
                counts["fresh"] += 1
                pending.append(name)
        print(json.dumps({"counts": counts, "pending_head": pending[:12],
                          "other_lean": other_lean_processes(),
                          "avail": available()}))
        return
    lock = open(LOCK, "w")
    fcntl.flock(lock, fcntl.LOCK_EX)
    state = load_state()
    disk = shutil.disk_usage(S).free
    with open(os.path.join(LOGS, "build.log"), "a") as summary:
        summary.write(json.dumps({"event": "start", "time": time.strftime("%FT%TZ", time.gmtime()),
                                  "free": disk, "pid": os.getpid(),
                                  "args": {k: v for k, v in vars(args).items()
                                           if k not in ("packages", "lean", "lock")}}) + "\n")
        counts = {"ok": 0, "fail": 0, "skip": 0, "fresh": 0, "killed": 0, "timeout": 0}
        for name in order:
            if only and name not in only:
                continue
            if not deps_ok(name, state, cache):
                state[name] = {"status": "skip", "trace": trace(name, state, cache)}
                counts["skip"] += 1
                save_state(state)
                continue
            if up_to_date(name, state, cache):
                counts["ok"] += 1
                continue
            avail = available()
            others = other_lean_processes()
            if avail < MEMORY_FLOOR or len(others) > args.max_lean_others:
                summary.write(json.dumps({"event": "memory-pause", "avail": avail,
                                          "other_lean": len(others), "m": name}) + "\n")
                summary.flush()
            while avail < MEMORY_FLOOR or len(others) > args.max_lean_others:
                time.sleep(5)
                avail = available()
                others = other_lean_processes()
            free = shutil.disk_usage(S).free
            if free < args.disk_floor:
                summary.write(json.dumps({"event": "disk-stop", "free": free}) + "\n")
                print("DISK STOP", free)
                break
            rec = compile_one(name, state, cache, args)
            counts["fresh"] += 1
            counts[rec["status"]] += 1
            line = {"m": name, "status": rec["status"], "exit": rec["exit"],
                    "time": rec["time"], "rss_kb": rec["rss_kb"],
                    "wall": rec["wall"], "anon_peak_kb": rec["anon_peak_kb"],
                    "free": shutil.disk_usage(S).free}
            summary.write(json.dumps(line) + "\n")
            summary.flush()
            save_state(state)
            with open(os.path.join(S, "status.txt"), "w") as st:
                st.write(json.dumps({"last": name, **counts, "at": time.strftime("%FT%TZ", time.gmtime()), "free": free}) + "\n")
            if rec["status"] != "ok":
                print(rec["status"].upper(), name, flush=True)
            if args.pass_limit and counts["fresh"] >= args.pass_limit:
                break
        summary.write(json.dumps({"event": "end", **counts, "free": shutil.disk_usage(S).free,
                                  "time": time.strftime("%FT%TZ", time.gmtime())}) + "\n")
    print(json.dumps(counts))


if __name__ == "__main__":
    main()
