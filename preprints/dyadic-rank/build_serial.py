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
waits while MemAvailable is below 16 GiB and stops below the disk floor.
Nothing outside S is written except the lock file.

Usage: build_serial.py --scratch S [--packages PKGS] [--lean LEAN]
       [--lock LOCK] [--order FILE] [--pass-limit N] [--disk-floor BYTES]
"""
import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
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


def compile_one(name, state, cache, floor):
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
    with open(log, "wb") as out:
        out.write((" ".join(cmd) + "\n").encode())
        out.flush()
        tm = subprocess.run(
            ["/usr/bin/time", "-f", "%e %M", "-o", timef] + cmd,
            cwd=LEAN_SRC, env=env, stdout=out, stderr=subprocess.STDOUT)
    elapsed, rss = "", ""
    if os.path.exists(timef):
        with open(timef) as handle:
            parts = handle.read().split()
        if len(parts) >= 2:
            elapsed, rss = parts[0], parts[1]
    status = "ok" if tm.returncode == 0 else "fail"
    if status != "ok" and name != "AUDIT":
        if os.path.exists(olean_path(name)):
            os.remove(olean_path(name))
    with open(log, "rb") as handle:
        data = handle.read()
    state[name] = {"status": status, "trace": trace(name, state, cache),
                   "exit": tm.returncode, "time": elapsed, "rss_kb": rss,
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
    state = load_state()
    cache = {}
    lock = open(LOCK, "w")
    fcntl.flock(lock, fcntl.LOCK_EX)
    disk = shutil.disk_usage(S).free
    with open(os.path.join(LOGS, "build.log"), "a") as summary:
        summary.write(json.dumps({"event": "start", "time": time.strftime("%FT%TZ", time.gmtime()),
                                  "free": disk, "pid": os.getpid()}) + "\n")
        counts = {"ok": 0, "fail": 0, "skip": 0, "fresh": 0}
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
            if avail < MEMORY_FLOOR:
                summary.write(json.dumps({"event": "memory-pause", "avail": avail}) + "\n")
                summary.flush()
                while available() < MEMORY_FLOOR:
                    time.sleep(60)
            free = shutil.disk_usage(S).free
            if free < args.disk_floor:
                summary.write(json.dumps({"event": "disk-stop", "free": free}) + "\n")
                print("DISK STOP", free)
                break
            rec = compile_one(name, state, cache, args.disk_floor)
            counts["fresh"] += 1
            counts[rec["status"]] += 1
            line = {"m": name, "status": rec["status"], "exit": rec["exit"],
                    "time": rec["time"], "rss_kb": rec["rss_kb"],
                    "free": shutil.disk_usage(S).free}
            summary.write(json.dumps(line) + "\n")
            summary.flush()
            save_state(state)
            with open(os.path.join(S, "status.txt"), "w") as st:
                st.write(json.dumps({"last": name, **counts, "at": time.strftime("%FT%TZ", time.gmtime()), "free": free}) + "\n")
            if rec["status"] == "fail":
                print("FAIL", name, flush=True)
            if args.pass_limit and counts["fresh"] >= args.pass_limit:
                break
        summary.write(json.dumps({"event": "end", **counts, "free": shutil.disk_usage(S).free,
                                  "time": time.strftime("%FT%TZ", time.gmtime())}) + "\n")
    print(json.dumps(counts))


if __name__ == "__main__":
    main()
