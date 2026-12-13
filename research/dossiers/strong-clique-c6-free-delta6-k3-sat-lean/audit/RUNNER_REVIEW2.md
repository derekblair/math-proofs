# Adversarial Runner Re-Review (`STRC6/d6sat/RUNNER_REVIEW2.md`): `run_low_d6_candidate_v2.sh`

- **Date:** 2026-11-30 (PST)
- **Reviewer Role:** Fresh, independent adversarial re-review (`BRIEF_D6REV.md` Part A).
- **Target Reviewed:** [`STRC6/d6sat/run_low_d6_candidate_v2.sh`](file:///workspace/research/STRC6/d6sat/run_low_d6_candidate_v2.sh) (`60` lines, `3,804` bytes, mode **`0644`** *(not executable yet)*, `bash -n` OK, SHA-256 `db0e3d214a31958402ce1106566a668283b29f27435c9da84fc26402c7906015`).
- **Baseline & Peer Scripts Audited (read-only):**
  - [`STRC6/run_low_d5.sh`](file:///workspace/research/STRC6/run_low_d5.sh) (`27` lines, mode `0755`, SHA-256 `c5f761b252d909a4e077e7101b438f6f20d81c0e91d270040fd2472426fbce63`)
  - [`STRC6/d6sat/run_low_d6_candidate.sh`](file:///workspace/research/STRC6/d6sat/run_low_d6_candidate.sh) (v1, `34` lines, mode `0755`, SHA-256 `aa41674ca6e897c215e7d710c8bcdc54313ca0b9b770a8333b836237f1180806`)
  - [`STRC6/run_low_lean_candidate_v3.sh`](file:///workspace/research/STRC6/run_low_lean_candidate_v3.sh) (`32` lines, mode `0755`, SHA-256 `a45822e74ee672c4ed20469be99ab3e57faa4d6d7f503cbedcef1078e58c4056`)
  - [`STRC6/d6sat/RUNNER_REVIEW.md`](file:///workspace/research/STRC6/d6sat/RUNNER_REVIEW.md) (§4 reference patch, SHA-256 `3dc2695ed714bce54287465261bc3bf970d0d1baca2083358dc241f22062ee9a`)
  - [`STRC6/tools/tinycap.py`](file:///workspace/research/STRC6/tools/tinycap.py) (`81` lines), [`sched/memacct.py`](file:///workspace/research/sched/memacct.py) (`7a0019ab...`), [`sched/memacct_v2.py`](file:///workspace/research/sched/memacct_v2.py) (`fb6b78df...`)
- **Method & Safety Compliance:** The real `run_low_d6_candidate_v2.sh` was **never executed** and **never modified**. All dynamic tests ran strictly in `/tmp/d6rev/` (`nice -n 19`, `timeout 300`, `ulimit -Sv 1500000`) on an isolated copy (`/tmp/d6rev/run_v2.sh`) with only `LOG`, `mkdir -p`, and `LOCK` redirected to `/tmp/d6rev/{run_low_d6.log,test.lock}`, running trivial commands only (`true`, `bash -c ...`, `echo`, `sleep`, mock `/tmp/d6rev/bin/lean`). `W=29`, `sched/memacct*.py`, `/tmp/strc6_lean.lock`, `d5_batch/`, `d5_lemmas/`, and all Lean/LRAT/`cake_lpr` binaries were completely untouched.

---

## (1) Exact Diffs (vs. `RUNNER_REVIEW.md` §4, `run_low_d5.sh`, v1, and `run_low_lean_candidate_v3.sh`)

### 1.1 Diff vs. `RUNNER_REVIEW.md` §4 Reference Patch (`L131–189`)
Verified via `diff -u`: **100% byte-identical** except for the single added header comment on line 2:
```diff
 #!/bin/bash
+# CANDIDATE v2 (2026-11-30): verbatim reference patch from RUNNER_REVIEW.md section 4 (D6FIX); v1 run_low_d6_candidate.sh kept unchanged. NOT yet re-reviewed; NOT used.
 # run_low_d6.sh (fixed per STRC6/d6sat/RUNNER_REVIEW.md B1, M1-M4, m1-m4):
```

### 1.2 Structural Diff vs. `STRC6/run_low_d5.sh`, `run_low_d6_candidate.sh` (v1), and `STRC6/run_low_lean_candidate_v3.sh`

| Aspect | `STRC6/run_low_d5.sh` | v1 (`run_low_d6_candidate.sh`) | `run_low_lean_candidate_v3.sh` | **v2 (`run_low_d6_candidate_v2.sh`)** |
|---|---|---|---|---|
| **Mode** | `0755` | `0755` | `0755` | **`0644`** *(must `chmod 0755` on deploy — m1)* |
| **Arg check** | `need 1..4000`, no `$# ≥ 1` | `need 1..4000`, no `$# ≥ 1` | `need 100..1000`, `$# ≥ 1`, `basename=lean` | `need 1..4000`, `$# ≥ 1`, stderr `rc=2` *(0-arg hits `${1:?need}` `rc=1` — m4)* |
| **Log path** | `STRC6/d5_batch/run_low_d5.log` | `/tmp/D6SAT/run_low_d6.log` (unchecked `mkdir`) | `STRC6/run_low_lean.log` | `/tmp/D6SAT/run_low_d6.log`, `mkdir -p \|\| exit 70`, quoted `"$LOG"` |
| **Shared lock** | None | `flock -w "$MAXWAIT" 8` held across `while busy` (starves Lean up to 1h); FD 8 leaked everywhere | `flock -w "$MAXWAIT" 8` on `/tmp/strc6_lean.lock` (held across 20s poll; FD 8 closed on gate/sleep/leancap) | `flock -w "$rem" 8` on `/tmp/strc6_lean.lock`, **`flock -u 8` before `sleep`**, FD 8 closed (`8>&-`) on `busy`, `sleep`, `tinycap`, heavy `setsid`, and `_hc`'s `sleep 0.2` |
| **`MAXWAIT`** | None (loops forever) | Unvalidated (`abc` → false `rc=75`, `1.5` → infinite loop, `+29s` overshoot) | `1500` (unvalidated) | `3600`, regex `^[0-9]+$` *(bug on leading-zero `08`/`09` — M2)*, clamped `s=$((rem<30?rem:30))`, `first=1` for `MAXWAIT=0` |
| **`busy()` gate** | `$W` 150s+`rc=75`, `/workspace < 17G`, `pgrep`, `memacct.py` / `memacct_v2.py` (`need≤300`) | Identical to `d5` | `memacct_lean_candidate_v3.py` (`MODE=RELAXED/W29_PARITY`) | **100% functionally identical to `d5`** (adds `"$W"`, `"$MA"`, `python3 -B`) |
| **Tiny (`≤300`)** | `tinycap.py`, `kill -$1 $TP` | Same as `d5` (FD 8 leaked, `INT` startup race) | N/A (`leancap_candidate_v3.py`, `kill -TERM $TP`, `8>&-`) | `python3 -B tinycap.py ... <&0 8>&-`, `kill -TERM "$TP"` *(repeat-sig `trap -` bug — M1)* |
| **Heavy (`>300`)** | Foreground `nice 19` + `oom=1000` + `prlimit --as=$AS` (no traps) | Same as `d5` (FD 8 leaked + orphan on `TERM`) | N/A | `setsid nice -n 19 bash -c 'echo 1000 > /proc/self/oom_score_adj; exec prlimit --as='"$AS"' "$@"' _ "$@" <&0 8>&- & JP=$!` + `_hc` `TERM`/`INT`/`HUP` pgrp kill *(repeat-sig `trap -` bug — M1; `set +m` — m2)* |

---

## (2) Verification of Every `RUNNER_REVIEW.md` Finding (`B1`, `M1–M4`, `m1–m4`)

| ID | Original Finding in `RUNNER_REVIEW.md` | Status in v2 | Verification Evidence |
|---|---|---|---|
| **B1** | FD 8 leaked to all children; heavy path & `sleep` lack `TERM`/`INT`/`HUP` traps | **FIXED (single-signal); new repeat-signal bug M1** | `8>&-` added to `busy` (`L35`), `sleep` (`L40`), `tinycap.py` (`L50`), heavy `setsid` (`L55`), and `_hc` `sleep 0.2` (`L56`). Verified empirically: `fd8_present=False` in tiny/heavy/busy; single `SIGTERM`/`SIGINT` kills child+grandchild (`rc=143`/`137`) and frees lock immediately. *However*, `_hc`/`_tc` use `trap -` instead of `trap ''` → double-signal during cleanup causes premature wrapper death (see **M1**). |
| **M1** | Head-of-line lock starvation (`flock 8` held across `while busy; sleep 30`) | **TRULY FIXED** | `flock -u 8` (`L36`) runs before `sleep "$s"`; verified `lock_free_during_sleep=True` (Test 4). Atomic check-then-launch preserved: `busy 8>&- || break` runs while holding `flock 8` and never unlocks before launch. |
| **M2** | `${*:0:200}` array-slice bug (prepended `$0`, zero char truncation) | **TRULY FIXED** | `C="$*"; C="${C:0:300}"` (`L19`) used for `LOCK_TIMEOUT`, `GATE_TIMEOUT`, `START`, `END`. Verified Test 2: `echo A*400` truncated to 300 chars with no `$0` prefix. |
| **M3** | Unvalidated `MAXWAIT` (`abc` → `rc=75`, `1.5` → infinite loop) + `+29s` overshoot | **MOSTLY FIXED; new octal bug M2** | `abc`/`1.5`/`-1` → `rc=2`; `MAXWAIT=0` works cleanly (`LOCK_TIMEOUT`/`GATE_TIMEOUT` in `0.01 s`, no overshoot); sleep clamped to `rem`. *However*, `^[0-9]+$` accepts `08`/`09`/`010`, causing bash octal parse error that breaks out of `while true` and bypasses `busy()`+`flock` (see **M2**). |
| **M4** | `TINY=1` trap sends `kill -$1 $TP` (`SIGINT` startup-window hang) | **FIXED (single-signal); shares M1** | `_tc` sends `kill -TERM "$TP"` (`L51`), matching `run_low_lean_candidate_v3.sh:28`. Verified Test 5 (`TINY+grandchild SIGINT -> rc=143, gc_alive=False, lock_free=True`). |
| **m1** | Missing `[ "$#" -ge 1 ]` check before `flock` | **FIXED** *(minor 0-arg `rc=1` quirk — m4)* | `./run_v2.sh 100` exits `rc=2` on stderr without touching lock/log. 0-arg `./run_v2.sh` hits `${1:?need}` (`rc=1`). |
| **m2** | Unchecked `mkdir -p`, unquoted vars, `python3` without `-B`, stale comment | **TRULY FIXED** | `mkdir -p /tmp/D6SAT \|\| ... exit 70`, `"$LOG"`, `"$W"`, `"$MA"`, `python3 -B`, accurate header comments. |
| **m3** | Non-`exec` grandchildren (`cake_lpr_safe` → `cake_lpr.bin`) require pgrp kill | **FIXED (single-signal); shares M1, m2, m3** | `setsid` puts child+grandchild in PGID `$JP`; `_hc` sends `TERM` then `KILL` to `-"$JP"`. Verified Test 5 & Test 6 (single `SIGTERM` on `SIGTERM`-ignoring child+grandchild → `rc=137`, zero survivors). |
| **m4** | Non-75 `memacct*.py` errors spin until timeout | **ACCEPTED / UNCHANGED** | Intentionally left fail-closed (`GATE_TIMEOUT rc=75` under bounded `MAXWAIT`), matching `RUNNER_REVIEW.md` m4 note. |

---

## (3) Deep Checklist Audit: Gate Parity, W=29, `flock`, `MAXWAIT`, `setsid`/TTY, and Traps

1. **Gate Parity with `STRC6/run_low_d5.sh` — PASS (100%):**
   - `busy()` (`L20–24`) is functionally byte-for-byte identical to `run_low_d5.sh:11-15`:
     - W=29 freshness check (`< 150 s` AND `tail -c 600 "$W" | tail -1 | grep -q 'rc=75'`), strictly read-only.
     - `/workspace` free disk check `< 17` GiB (`df -BG --output=avail /workspace | tail -1 | tr -dc 0-9`).
     - `pgrep -f 'v149_case.py|v149_c7case.py|l8split_cert.py l 7 '`.
     - Exact `memacct.py` (`need > 300`, `MARGIN=1500`) vs `memacct_v2.py` (`need ≤ 300`, `MARGIN=300`) split.
   - Execution parity verified empirically (Tests 3 & 11): `nice=19`, `oom_score_adj=1000`, `RLIMIT_AS=4294967296` (`4194304 KiB` soft/hard), `AS=12000000000` (`11718750 KiB`) for `*/bin/lean * -M <= 3000`, and `prlimit --as=$AS "$@"` passes command flags (`-q --lrat=true --binary=true -c`) without option permutation (`util-linux 2.41.5` `prlimit` stops scanning at argv[0]).
2. **W=29 & Frozen File Safety — PASS:**
   - `$W` (`/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log`) is only read (`stat -c %Y`, `tail -c 600`), never written (verified mtime unchanged: `Sat Nov 28 09:42:10 2026`).
   - `sched/memacct.py` (`7a0019ab...`) and `sched/memacct_v2.py` (`fb6b78df...`) are untouched and invoked with `python3 -B` (zero `.pyc` writes).
   - Zero writes to `/workspace` or `d5_batch/`.
3. **`flock` Serialization, FD 8 Closure, & Atomic Check-Then-Launch — PASS (subject to M1/M2/m2):**
   - Verified empirically: `busy 8>&-` closes `/proc/self/fd/8` inside `busy` and its children while keeping `flock 8` held in the parent shell (`BUSY_FD8_CLOSED, LOCK_STILL_HELD`).
   - `flock -u 8` releases the lock before `sleep "$s"` (`lock_free_during_sleep=True`), preventing head-of-line starvation of `run_low_lean_candidate_v3.sh` and `TINY=1` jobs.
   - When `busy 8>&-` returns `1` (admit), `|| break` exits the loop while STILL holding `flock 8`, preserving atomic check-then-launch (zero TOCTOU race).
   - FD 8 is closed on every child (`busy`, `sleep`, `tinycap.py`, heavy `setsid`, `_hc` `sleep 0.2`).
4. **`setsid` + Process-Group Kill — Own-Group Safety & TTY Behavior:**
   - **Risk of killing the wrapper's own process group (`kill -- -"$JP"`): NONE.** On Linux, the kernel holds a `PIDTYPE_PGID` reference on the wrapper's active PGID while the wrapper is alive, so `alloc_pid()` can never assign the wrapper's PGID to the newly forked child `$JP`. Verified in Test 12 (`wrapper pid/pgid=1950002/1949999`, `child pid=pgid=sid=1950155`). Two edge caveats: (i) if `SIGTERM` arrives in the ~1–5 ms startup window before `setsid(2)` runs, PGID `$JP` does not exist yet (`ESRCH` — add `"$JP"` alongside `-"$JP"`, **m3**); (ii) if `SHELLOPTS=monitor` is exported, bash enables `set -m`, making `setsid` see `getpgrp()==getpid()` and fork a detached child (`pid != JP`) while immediately returning `rc=0` (**m2** — add `set +m`).
   - **Risk of the heavy job reading the TTY:** Empirically tested on a real PTY (Test 9):
     - Explicit `open("/dev/tty")` fails cleanly with **`ENXIO`** (`NO_CTTY_ENXIO`), because `setsid()` detaches the new session from any controlling terminal.
     - **However**, because line 55 preserves `<&0` (so piped/redirected stdin like `cmd < file` works — verified in Test 3), if the wrapper is run **backgrounded inside an interactive TTY** (`./run_low_d6.sh 400 cmd &`), the `setsid` child has `current->signal->tty == NULL`, which **bypasses Linux `n_tty` `SIGTTIN` job control** and allows `read(0)` to steal keystrokes from the interactive terminal (empirically verified: `HEAVY_STOLE_TTY:SECRET_KEYSTROKE`, whereas `tinycap.py` uses `os.setpgid(0,0)` and gets stopped by `SIGTTIN`). Practical impact for D6 batch commands (`cadical`, `drat-trim`, `cake_lpr_safe`, `python3`) is nil because none read stdin from a TTY; interactive callers backgrounding a stdin-reading command should pass `</dev/null`.
5. **Independent Reproduction of Coordinator Smoke Results (`LOG.md` 01:14) — ALL CONFIRMED:**
   Every smoke test in `/workspace/research/LOG.md` (`01:14 PST`) was independently reproduced on `/tmp/d6rev/run_v2.sh` (`nice -n 19`, `timeout 300`, `ulimit -Sv 1500000`):

| Smoke Check | Observed Result (`/tmp/d6rev/run_v2.sh`) | Matches `LOG.md` 01:14? |
|---|---|---|
| Bad `need` (`0`, `-5`, `4001`, `abc`, `010`), no cmd, `MAXWAIT=abc`/`1.5`/`-1` | All `rc = 2` on stderr; lock/log untouched | **YES** |
| Held lock + `MAXWAIT=1` (and `MAXWAIT=0`) | `LOCK_TIMEOUT`, `rc = 75` (`1.01 s` / `0.01 s`), `$C` truncated to 300 chars | **YES** |
| Free lock + busy + `MAXWAIT=0` | `GATE_TIMEOUT`, `rc = 75` (`0.01 s`), lock freed | **YES** |
| Tiny (`100`) & Heavy (`400`) rc passthrough (`true`, `exit 42`) | Tiny `0`/`42`; Heavy `0`/`42`; FD 8 closed on both | **YES** |
| `SIGTERM` / `SIGINT` (`SIG_DFL` parent) on Heavy (`400`) w/ grandchild | `rc = 143`, `gc_alive = False`, `lock_free = True`, `END rc=143 (sig TERM/INT)` logged | **YES** |
| `SIGTERM` on Heavy (`400`) ignoring `SIGTERM` w/ grandchild | Escalated to `SIGKILL` after `0.2 s` → `rc = 137`, `c_alive = False`, `gc_alive = False`, `lock_free = True` | **YES** |
| `SIGTERM` / `SIGINT` (`SIG_DFL` parent) on Tiny (`100`) w/ grandchild | `rc = 143`, `gc_alive = False`, `lock_free = True`, `END rc=143 (sig TERM/INT)` logged | **YES** |
| `SIGTERM` / `SIGINT` during gate-wait `sleep` | `rc = 143` / `130`, `lock_free_during_sleep = True`, `lock_free_after = True` | **YES** |

---

## (4) New Findings on `run_low_d6_candidate_v2.sh` (BLOCKING / MAJOR / MINOR) with Exact Fixes

### BLOCKING
- **None (0 BLOCKING).** All `RUNNER_REVIEW.md` blocking/major defects under normal single-signal, decimal-`MAXWAIT`, non-`SHELLOPTS=monitor` invocations are fixed; gate parity, W=29 safety, FD-8 closure, and lock-free sleeping all hold.

### MAJOR

1. **[MAJOR — N1] Repeat-signal cleanup abort (`trap - TERM INT HUP` instead of `trap '' TERM INT HUP` in `_tc` and `_hc`, `L51` & `L56`).**
   - **Mechanism & Empirical Reproduction (Tests 6 & 7):** Inside `_hc` (`L56`) and `_tc` (`L51`), `trap - TERM INT HUP` resets signal dispositions to **`SIG_DFL`** (instant death) BEFORE running `sleep 0.2 8>&-; kill -KILL -- -"$JP"; wait "$JP"` (or `wait "$TP"` while `tinycap.py` runs `killall()`). Sending a second `SIGTERM` (or `SIGTERM` followed by `SIGHUP` on pane close, or double Ctrl-C) `50 ms` later terminates the wrapper immediately via `SIG_DFL`:
     - **Heavy path (Test 6):** Wrapper exited `rc = -15`, **never ran `kill -KILL -- -"$JP"`**, left both the `SIGTERM`-ignoring heavy child AND grandchild **running as orphans (`c_alive=True gc_alive=True`)**, skipped the `END` log line, and **released `/tmp/strc6_lean.lock` immediately** while the heavy orphan was still consuming RAM!
     - **Tiny path (Test 7):** Wrapper exited `rc = -15`, skipped the `END` log line, and released `/tmp/strc6_lean.lock` immediately (`lock_free_immed=True`) before `tinycap.py` finished reaping its descendants.
   - **Exact Fix (`L51`, `L56`):** Replace `trap - TERM INT HUP` inside `_tc` and `_hc` with **`trap '' TERM INT HUP`** (ignore repeated signals while bounded cleanup completes and reaps the child). Verified in `/tmp/d6rev/run_v2_fixed.sh`: double `SIGTERM` (`50 ms` apart) now cleanly escalates to `SIGKILL`, exits `rc = 137`, leaves `c_alive=False gc_alive=False`, holds lock until exit, and logs `END rc=137 (sig TERM)`.

2. **[MAJOR — N2] Leading-zero `MAXWAIT` (`08`/`09`/`010`) octal arithmetic error fails OPEN, bypassing BOTH `busy()` AND `flock` (`L14`, `L31`, `L37`).**
   - **Mechanism & Empirical Reproduction (Test 2 & `test_edge.py`):** Line 14 validates `[[ "$MAXWAIT" =~ ^[0-9]+$ ]]`, which accepts leading-zero strings (`08`, `09`, `010`). When `busy()` returns `0` (busy), line 36 runs **`flock -u 8`** (unlocking the lock) and line 37 evaluates `rem=$(( MAXWAIT - ($(date +%s) - T0) ))`. Bash arithmetic parses `08`/`09` as invalid octal (`08: value too great for base`), **aborting the `while true` loop and falling straight through to line 46 (`START`) — executing the heavy job even though `busy()` rejected it AND without holding `flock 8`!** Empirically reproduced: `MAXWAIT=08` against a forced-busy gate ran `bash -c 'echo RAN_DESPITE_BUSY; exit 42'` and logged `START` + `END rc=42`! (And `MAXWAIT=010` silently uses octal `8` in arithmetic vs decimal `10` in `flock -w`.)
   - **Exact Fix (`L14`):** Change `^[0-9]+$` to **`^(0|[1-9][0-9]*)$`** (matching line 11's anti-octal regex, plus `0`). Verified in `/tmp/d6rev/run_v2_fixed.sh`: `08`, `09`, `010` all fail fast with `rc = 2`; `0` still passes cleanly (`rc = 0`).

### MINOR

3. **[MINOR — m1] File mode is `0644` (not executable).**
   - `run_low_d6_candidate_v2.sh` has permissions `-rw-r--r--` (`0644`), unlike `run_low_d5.sh`, v1, and `run_low_lean_candidate_v3.sh` (`0755`). Direct invocation (`$RUN 250 ...`) fails with `Permission denied` (`rc = 126`) unless promoted with `chmod 0755`.
   - **Fix:** `chmod 0755` when installing as `STRC6/d6sat/run_low_d6.sh` (already noted in `PLAN_D6_v2.md:475`).

4. **[MINOR — m2] Missing `set +m` breaks `setsid` `JP == PGID` & `wait` if `SHELLOPTS=monitor` is exported (`L10`, `L55`).**
   - Empirically reproduced (Test 10): with `SHELLOPTS=monitor`, bash enables job control inside the script, causing `setsid` to see `getpgrp() == getpid()`, fork a detached child (`pid != JP`), and immediately exit `rc = 0` — releasing `flock` early, misreporting `rc = 0` (on an `exit 7` job!), and breaking `kill -- -"$JP"`.
   - **Fix:** Add **`set +m`** at the top of the script (before line 10). Verified in `/tmp/d6rev/run_v2_fixed.sh`: `SHELLOPTS=monitor` now keeps `pid == pgid == JP` and accurately returns `rc = 7`.

5. **[MINOR — m3] `setsid` startup-window `ESRCH` before `setsid(2)` (`L56`) & TTY FD-0 `SIGTTIN` bypass (`L55`).**
   - If `SIGTERM` hits `_hc` in the ~1–5 ms before `setsid(2)` completes, PGID `$JP` does not yet exist (`kill -- -"$JP"` gets `ESRCH`). **Fix (`L56`):** Include `"$JP"` alongside `-"$JP"`: `kill -TERM -- -"$JP" "$JP" 2>/dev/null; sleep 0.2 8>&-; kill -KILL -- -"$JP" "$JP" 2>/dev/null` (still never touches the wrapper's own PGID).
   - For interactive callers backgrounding a stdin-reading command on a TTY, `<&0` + `setsid` bypasses `SIGTTIN` (Test 9); document `</dev/null` for interactive background use (no impact on D6 batch binaries).

6. **[MINOR — m4] Residual inherited nits (`L10`, `L34`, `L24`).**
   - 0-argument invocation (`./run_low_d6_candidate_v2.sh`) hits `need=${1:?need}` (`L10`) and exits `rc = 1` instead of usage `rc = 2`. **Fix:** `[ "$#" -ge 2 ] || { echo "usage: $0 <need 1..4000> <cmd...>" >&2; exit 2; }; need=$1; shift`.
   - `SIGTERM` while blocked inside foreground `flock -w "$rem" 8` (`L34`) kills the wrapper (`SIG_DFL`) and leaves the idle `flock` process orphaned until the lock holder unlocks, at which point `flock` exits immediately (zero deadlock, zero persistent lock hold; identical to `run_low_lean_candidate_v3.sh:16`).
   - Non-75 errors from `memacct*.py` (`L24`) remain fail-closed to `GATE_TIMEOUT rc=75` (`RUNNER_REVIEW.md` m4).

---

## (5) Minimal Verified Hardening Diff (Recommended Before Promoting v2 → `run_low_d6.sh`)

All 4 lines below were tested on `/tmp/d6rev/run_v2_fixed.sh` (`bash -n` OK; fixes N1, N2, m2, m3, m4; then `chmod 0755` for m1):

```diff
--- run_low_d6_candidate_v2.sh
+++ run_low_d6.sh
@@ -7,11 +7,13 @@
 # Logs to /tmp/D6SAT/run_low_d6.log (zero writes to d5_batch/ or /workspace).
 # Shares flock /tmp/strc6_lean.lock with run_low_lean_candidate_v3.sh (never held during sleep,
 # FD 8 closed on all children, clean pgrp signal cleanup, integer-validated MAXWAIT -> rc=75).
-need=${1:?need}; shift
+set +m
+[ "$#" -ge 2 ] || { echo "usage: $0 <need 1..4000> <cmd...>" >&2; exit 2; }
+need=$1; shift
 [[ "$need" =~ ^[1-9][0-9]*$ ]] && [ "$need" -ge 1 ] && [ "$need" -le 4000 ] && [ "$#" -ge 1 ] \
   || { echo "usage: $0 <need 1..4000> <cmd...>" >&2; exit 2; }
 MAXWAIT=${MAXWAIT:-3600}
-[[ "$MAXWAIT" =~ ^[0-9]+$ ]] || { echo "MAXWAIT must be a non-negative integer" >&2; exit 2; }
+[[ "$MAXWAIT" =~ ^(0|[1-9][0-9]*)$ ]] || { echo "MAXWAIT must be a non-negative integer" >&2; exit 2; }
 TINY=0; MARGIN=1500; [ "$need" -le 300 ] && { TINY=1; MARGIN=300; }
 W=/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log
 LOG=/tmp/D6SAT/run_low_d6.log
@@ -48,12 +50,12 @@
 if [[ " $* " == *"/bin/lean "* ]] && [[ " $* " =~ \ -M\ ([0-9]+)\  ]] && [ "${BASH_REMATCH[1]}" -le 3000 ]; then AS=12000000000; fi
 if [ $TINY = 1 ]; then
   python3 -B /workspace/research/STRC6/tools/tinycap.py "$need" "$LOG" -- "$@" <&0 8>&- & TP=$!
-  _tc(){ trap - TERM INT HUP; kill -TERM "$TP" 2>/dev/null; wait "$TP"; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
+  _tc(){ trap '' TERM INT HUP; kill -TERM "$TP" 2>/dev/null; wait "$TP"; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
   trap '_tc TERM' TERM; trap '_tc INT' INT; trap '_tc HUP' HUP
   wait "$TP"; rc=$?; trap - TERM INT HUP
 else
   setsid nice -n 19 bash -c 'echo 1000 > /proc/self/oom_score_adj; exec prlimit --as='"$AS"' "$@"' _ "$@" <&0 8>&- & JP=$!
-  _hc(){ trap - TERM INT HUP; kill -TERM -- -"$JP" 2>/dev/null; sleep 0.2 8>&-; kill -KILL -- -"$JP" 2>/dev/null; wait "$JP" 2>/dev/null; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
+  _hc(){ trap '' TERM INT HUP; kill -TERM -- -"$JP" "$JP" 2>/dev/null; sleep 0.2 8>&-; kill -KILL -- -"$JP" "$JP" 2>/dev/null; wait "$JP" 2>/dev/null; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
   trap '_hc TERM' TERM; trap '_hc INT' INT; trap '_hc HUP' HUP
   wait "$JP"; rc=$?; trap - TERM INT HUP
 fi
```

Runner: OK-WITH-NOTES
