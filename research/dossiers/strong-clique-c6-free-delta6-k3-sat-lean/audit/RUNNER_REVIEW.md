# Adversarial Runner Review (`STRC6/d6sat/RUNNER_REVIEW.md`): `run_low_d6_candidate.sh`

- **Date:** 2026-11-30 (PST)
- **Reviewer Role:** Fresh, independent adversarial review (`BRIEF_D6FIX.md`).
- **Target Reviewed:** [`STRC6/d6sat/run_low_d6_candidate.sh`](file:///workspace/research/STRC6/d6sat/run_low_d6_candidate.sh) (`34` lines, mode `0755`, `bash -n` OK, SHA-256 `aa41674ca6e897c215e7d710c8bcdc54313ca0b9b770a8333b836237f1180806`).
- **Baseline & Peer Scripts Audited (read-only):**
  - [`STRC6/run_low_d5.sh`](file:///workspace/research/STRC6/run_low_d5.sh) (`27` lines, mode `0755`, SHA-256 `c5f761b252d909a4e077e7101b438f6f20d81c0e91d270040fd2472426fbce63`)
  - [`STRC6/run_low_lean_candidate_v3.sh`](file:///workspace/research/STRC6/run_low_lean_candidate_v3.sh) (`32` lines, mode `0755`, SHA-256 `a45822e74ee672c4ed20469be99ab3e57faa4d6d7f503cbedcef1078e58c4056`)
  - [`STRC6/tools/tinycap.py`](file:///workspace/research/STRC6/tools/tinycap.py) (`81` lines, SHA-256 `979124d594a87b6ec11c1e7d821c56c4bb014ce9c4fbcaacb6ae5dab597d1ed4`)
  - [`sched/memacct.py`](file:///workspace/research/sched/memacct.py) (`67` lines, SHA-256 `7a0019ab953d66f79df8ea35da5ed0d6c74aa3ca0522538b6a7408e627ef3dd7`)
  - [`sched/memacct_v2.py`](file:///workspace/research/sched/memacct_v2.py) (`83` lines, SHA-256 `fb6b78df036f33708fc2a1b395939b3f7bd750038ffeaa390c14d493a9f93b57`)
  - [`sched/memacct_lean_candidate_v3.py`](file:///workspace/research/sched/memacct_lean_candidate_v3.py) (`85` lines) and [`/workspace/tools/cake_lpr/cake_lpr_safe`](file:///workspace/tools/cake_lpr/cake_lpr_safe) (`21` lines)
- **Method & Safety Compliance:** `run_low_d6_candidate.sh` was **never executed** and **never modified**. Synthetic pure-bash unit probes reproducing the exact POSIX/bash semantics (`${*:0:200}`, `flock -w`, `[ ... -ge ... ]`, `SIGTERM` on non-interactive child exec and `sleep`) were run in isolation under `/tmp/d6fix/` (`nice -n 19`, `timeout 30`, `ulimit -v 1500000`). `W=29`, `memacct.py`, `memacct_v2.py`, `d5_batch/`, and `/workspace` were untouched.

---

## (1) Exact Diff vs. `STRC6/run_low_d5.sh` & Gate-Parity Check

```diff
--- /workspace/research/STRC6/run_low_d5.sh
+++ /workspace/research/STRC6/d6sat/run_low_d6_candidate.sh
@@ -1,4 +1,9 @@
 #!/bin/bash
+# run_low_d6_candidate.sh (2026-11-30, CANDIDATE, not yet reviewed): versioned copy of STRC6/run_low_d5.sh v5c for the Delta=6 SAT pipeline,
+# per d6sat/CRITIQUE_D6.md [B1]. Differences ONLY: (1) LOG=/tmp/D6SAT/run_low_d6.log (no writes to d5_batch/ or /workspace);
+# (2) takes flock /tmp/strc6_lean.lock (shared with run_low_lean_candidate_v3.sh) so at most one heavy STRC6 job runs at a time;
+# (3) gives up with rc=75 after MAXWAIT seconds (default 3600) of gate/lock waiting instead of waiting forever.
+# Gate logic (sched/memacct.py / memacct_v2.py, W=29 busy test, disk >= 17 GiB test, nice 19, oom_score_adj 1000, prlimit) unchanged.
...
@@ -7,13 +12,15 @@
-W=/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log; LOG=/workspace/research/STRC6/d5_batch/run_low_d5.log
+W=/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log; LOG=/tmp/D6SAT/run_low_d6.log; mkdir -p /tmp/D6SAT; MAXWAIT=${MAXWAIT:-3600}; T0=$(date +%s)
 busy(){ ... } # BYTE-FOR-BYTE IDENTICAL (lines 16-20 == run_low_d5.sh lines 11-15)
-while busy; do sleep 30; done
+exec 8>>/tmp/strc6_lean.lock
+flock -w "$MAXWAIT" 8 || { echo "$(date '+%F %T %Z') LOCK_TIMEOUT need=$need: ${*:0:200}" >> $LOG; exit 75; }
+while busy; do [ $(( $(date +%s) - T0 )) -ge "$MAXWAIT" ] && { echo "$(date '+%F %T %Z') GATE_TIMEOUT need=$need: ${*:0:200}" >> $LOG; exit 75; }; sleep 30; done
```

**Gate-Parity Verdict:** **YES** — every non-diff line (`need` validation `1..4000`, `TINY`/`MARGIN` split at `need ≤ 300`, `busy()` body, `AS=4294967296` / `12000000000` Lean rule, `tinycap.py` invocation, `nice -n 19` + `oom_score_adj=1000` + `prlimit --as=$AS` execution) is **byte-for-byte identical** to `STRC6/run_low_d5.sh`. Only the three documented changes were introduced. **However**, introducing `flock` (change #2) and `MAXWAIT` (change #3) exposed one **BLOCKING** lock-leak / orphan-child bug and four **MAJOR** implementation defects detailed below.

---

## (2) Checklist Audit: W=29 Safety, `flock`, `MAXWAIT`, Signals, Log Path, and `tinycap`

### 2.1 W=29 Safety — **PASS**
- **`sched/memacct.py` & `sched/memacct_v2.py` untouched:** Both scripts are called read-only via `python3 $MA $((need+MARGIN)) -q >/dev/null` (lines 19–20); both import only Python stdlib (`os, sys, json, time`), so no `.pyc` is written into `sched/__pycache__/`.
- **`busy()` byte-identical:** Lines 16–20 reproduce `run_low_d5.sh:11-15` verbatim:
  - Reads `$W` (`/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log`) strictly read-only (`stat -c %Y`, `tail -c 600`) and waits if modified `< 150 s` ago with `rc=75` on its last line.
  - Enforces `/workspace` free `≥ 17 GiB` (`df -BG --output=avail /workspace`).
  - Blocks if any `v149_case.py`, `v149_c7case.py`, or `l8split_cert.py l 7 ` driver is running.
  - Uses untouched `sched/memacct.py` with `MARGIN=1500` for all non-tiny (`need > 300`) jobs and `sched/memacct_v2.py` with `MARGIN=300` strictly for tiny (`need ≤ 300`) jobs.
- **Zero writes to W=29 or `d5_batch/` or `/workspace`:** The only filesystem writes are `mkdir -p /tmp/D6SAT`, appends to `/tmp/D6SAT/run_low_d6.log`, and `exec 8>>/tmp/strc6_lean.lock` (all on `/tmp`).
- **OOM priority preserved:** Heavy jobs run with `nice -n 19`, `oom_score_adj = 1000`, and `prlimit --as=4294967296`; tiny jobs run under `tinycap.py` (`nice 19`, `oom_score_adj = 1000`, `RLIMIT_AS = (need+200) MB`, `0.1 s` all-descendant RSS poll).

### 2.2 `flock` Semantics with `run_low_lean_candidate_v3.sh` — **FAIL (1 BLOCKING, 1 MAJOR)**
1. **Classic AB-BA Deadlock:** **NONE.** Both `run_low_d6_candidate.sh:21-22` and `run_low_lean_candidate_v3.sh:15-16` open the exact same existing inode `/tmp/strc6_lean.lock` (`-rw-r--r-- box:box`, never unlinked) on FD 8. The only second lock in the pipeline is `/tmp/cake_lpr.lock` (FD 9 inside `/workspace/tools/cake_lpr/cake_lpr_safe:8`). Neither `cake_lpr_safe` nor W=29 ever acquires `/tmp/strc6_lean.lock`, and `run_low_lean_candidate_v3.sh` never acquires `/tmp/cake_lpr.lock`. Lock ordering is a strict DAG (`/tmp/strc6_lean.lock` $\to$ `/tmp/cake_lpr.lock`). *(Caller discipline still forbids recursively invoking `run_low_d6` or `run_low_lean` from inside a job already launched by either runner, which would self-deadlock until `MAXWAIT`.)*
2. **Lock Held by Children — [BLOCKING B1]:** Unlike `run_low_lean_candidate_v3.sh:19,23,27` (which closes `8>&-` on its gate call, `sleep 20`, and `leancap_candidate_v3.py`, fixed per `RLCHK5` B4 and `RLCHK6` N6), `run_low_d6_candidate.sh` **never closes FD 8 on ANY subprocess**:
   - Line 33 (`else`, heavy path — used by **100% of `cadical`, `drat-trim`, and `cake_lpr_safe` jobs**): `nice`, `bash`, `prlimit`, and the heavy child binary ALL inherit open FD 8 holding the exclusive `flock`.
   - Line 23 (`sleep 30`): inherits FD 8.
   - Line 29 (`tinycap.py`): inherits FD 8 (Python 3 `subprocess.Popen` closes FDs for `tinycap.py`'s child via default `close_fds=True`, but `tinycap.py` itself holds FD 8).
   - Lines 16–20 (`busy()`): `stat`, `tail`, `grep`, `df`, `pgrep`, and `python3 $MA` transiently inherit FD 8.
   - **Empirical reproduction (`/tmp/d6fix` Tests 4 & 5):** Sending `SIGTERM` to a non-interactive bash script holding `flock 8` while executing `nice -n 19 bash -c 'exec sleep 4'` (or foreground `sleep 4`) causes the wrapper to exit immediately (`rc=143`) while the orphaned child **continues running AND keeps `/tmp/strc6_lean.lock` locked** until the orphan exits! In production, any harness timeout (`subprocess.run(..., timeout=...)`), `SIGINT`, or `SIGTERM` against `run_low_d6_candidate.sh` leaves an orphaned `cadical`/`cake_lpr.bin`/`drat-trim` holding the box-wide lock and consuming RAM, with no `END` log entry.
3. **Head-of-Line Lock Starvation — [MAJOR M1]:** Line 22 acquires `flock 8` **before** `while busy; do ... sleep 30; done` and holds it continuously for up to `MAXWAIT = 3600` seconds (1 hour). Whenever host `virtio_balloon` inflates (`MemAvailable ≈ 2.8–2.9 GB`, `W=29` paused), a heavy `run_low_d6_candidate.sh 1200` (`memacct.py 2700`) sleeps in `busy()` while holding `/tmp/strc6_lean.lock` for up to 1 hour, starving `run_low_lean_candidate_v3.sh 600` (`MAXWAIT = 1500` s, which could legally run immediately in `MODE=RELAXED`) into guaranteed `LOCK_TIMEOUT (rc=75)` and starving `TINY=1` jobs (`memacct_v2.py`). Releasing the lock before sleeping (`flock -u 8`) and re-acquiring before checking `busy` eliminates head-of-line starvation while preserving 100% atomic check-then-launch serialization (zero TOCTOU race).

### 2.3 `MAXWAIT` / `rc = 75` Correctness — **FAIL (2 MAJOR)**
1. **Bash Array-Slice Bug `${*:0:200}` — [MAJOR M2] (lines 22–23):** In bash, `${*:0:200}` on positional parameters `*` is an **array slice starting at `$0`**, NOT a 200-character string slice! Verified empirically (`Test 1`): it prepends `$0` (`/workspace/research/STRC6/d6sat/run_low_d6_candidate.sh`) and outputs up to 199 positional arguments with **zero character truncation** (an arbitrarily long `python3 -c ...` command dumps completely into `$LOG`). Computing `C="$*"; C="${C:0:300}"` once before `flock` (matching `run_low_lean_candidate_v3.sh:14`) fixes both.
2. **Unvalidated `MAXWAIT` & Sleep Overshoot — [MAJOR M3] (lines 15, 22–23):**
   - `MAXWAIT=abc` causes `flock -w abc 8` to exit `64` (`EX_USAGE`), which line 22's `||` misreports as `LOCK_TIMEOUT` with retryable **`rc=75`** instead of usage error **`rc=2`** (`Test 2`).
   - `MAXWAIT=1.5` (float) is **accepted** by `util-linux` `flock -w 1.5` (`rc=0`), after which line 23 `[ $(( $(date +%s) - T0 )) -ge "1.5" ]` fails with `[: 1.5: integer expression expected` (`rc=2`, falsy for `&&`), turning `while busy` into an **infinite loop that never exits `75`** (`Test 2 & Test 3`)!
   - Even for valid integer `MAXWAIT`, line 23 sleeps a fixed `30 s` after checking `elapsed >= MAXWAIT`, overshooting `MAXWAIT` by up to `+29 s` and performing one extra `busy()` check after `MAXWAIT` has already expired (e.g., `MAXWAIT=10` waits `30 s` and can still admit a job at `t=30 s`).

### 2.4 Signal Handling — **FAIL (part of BLOCKING B1 + MAJOR M4)**
- **Heavy (`else`) path (line 33):** Has **zero** `TERM`/`INT`/`HUP` trap. Killing the wrapper orphans `cadical` / `drat-trim` / `cake_lpr_safe` + `cake_lpr.bin` (still holding FD 8!), skips `END` logging, and leaves heavy jobs running unsupervised. Moreover, because `/workspace/tools/cake_lpr/cake_lpr_safe:12` runs `cake_lpr.bin` as a child (not `exec`) on its first attempt, a naive `kill $JP` would kill only the `cake_lpr_safe` shell and orphan `cake_lpr.bin`; launching the heavy job in its own process group (`setsid ... 8>&- & JP=$!`) and trapping `kill -TERM -- -$JP` kills the entire heavy process tree cleanly.
- **Gate wait `sleep 30` (line 23):** No `TERM`/`INT`/`HUP` trap and no `8>&-`; killing the wrapper during `sleep 30` orphans `sleep 30` holding FD 8 for up to 30 seconds (`Test 5`).
- **`TINY=1` path (lines 29–32) — [MAJOR M4]:** Identical to `RLCHK6` N1 (fixed in `run_low_lean_candidate_v3.sh:28`): backgrounded `python3 .../tinycap.py ... &` starts with `SIGINT = SIG_IGN` in non-interactive bash until `tinycap.py:63` installs its handler (~30–80 ms startup window). Line 30's `_tc(){ kill -$1 $TP ... }` sends `kill -INT $TP` on `SIGINT`, which is silently dropped by the kernel during startup, hanging `_tc` in `wait $TP` until the job completes. Changing `kill -$1 $TP` to `kill -TERM $TP` (and disarming traps inside `_tc` to prevent duplicate `END` lines on repeated signals) closes the race completely.

### 2.5 Log Path & `tinycap` Path — **PASS WITH NOTES (`m2` + `B1`/`M4`)**
- **Log path (`/tmp/D6SAT/run_low_d6.log`):** Eliminates all writes to frozen `STRC6/d5_batch/run_low_d5.log` and `/workspace`. Minor hardening (`m2`): check `mkdir -p /tmp/D6SAT || exit 70`, quote `"$LOG"`, `"$W"`, `"$MA"`, and update the stale line-12 comment (`Logs to STRC6/run_low.log.`).
- **`tinycap` path (`need ≤ 300`):** Gate (`sched/memacct_v2.py`, `MARGIN=300`) and `tinycap.py` containment (`PR_SET_CHILD_SUBREAPER`, `PR_SET_PDEATHSIG`, own pgrp, `nice 19`, `oom_score_adj=1000`, `RLIMIT_AS=(need+200) MB`, `0.1 s` RSS poll) are unchanged from `run_low_d5.sh` v5c. Once `8>&-` (`B1`), `kill -TERM $TP` (`M4`), and `python3 -B` (`m2`) are applied on lines 29–30, the `tinycap` path is sound.

---

## (3) Findings Summary (BLOCKING / MAJOR / MINOR) with Exact Fixes

### BLOCKING

1. **[B1] FD 8 (`/tmp/strc6_lean.lock`) is leaked to ALL child processes (`else` heavy path, `tinycap.py`, `sleep 30`, `busy()`), AND the heavy (`else`) path + `sleep 30` lack `TERM`/`INT`/`HUP` signal traps (`run_low_d6_candidate.sh:16-20, 23, 29, 33`).**
   - *Evidence:* Empirically reproduced in `/tmp/d6fix` Tests 4 & 5: sending `SIGTERM` to a non-interactive bash script holding `flock 8` while executing `nice -n 19 bash -c 'exec ...'` or foreground `sleep 30` (without `8>&-` and without signal traps) causes the wrapper to exit immediately (`rc=143`) while the orphaned heavy child (`cadical`, `drat-trim`, `cake_lpr_safe` + `cake_lpr.bin`) or orphaned `sleep 30` **continues running AND continues holding `/tmp/strc6_lean.lock`** until it finishes, with no `END` log line. Unlike `run_low_d5.sh` (which held no `flock`), adding `flock` on FD 8 turns the inherited heavy path into a box-wide lock-leak bug affecting both `run_low_lean_candidate_v3.sh` and subsequent D6 jobs. (In `RLCHK5`, the identical FD-8 leak / missing trap defect was rated **BLOCKING B4**.)
   - *Exact Fix:*
     1. Close FD 8 (`8>&-`) on `busy` (`busy 8>&-`), on `sleep` (`sleep "$s" 8>&-`), on `tinycap.py` (`... <&0 8>&- &`), and on the heavy (`else`) command (`setsid nice -n 19 bash -c ... <&0 8>&- & JP=$!`).
     2. Add `TERM`/`INT`/`HUP` traps around the wait `sleep` (matching `run_low_lean_candidate_v3.sh:23`: `kill $SP; wait $SP; exit 143/130/129`).
     3. Launch the heavy (`else`) job in its own process group (`setsid nice -n 19 bash -c ... <&0 8>&- & JP=$!`) and install `_hc` traps on `TERM`/`INT`/`HUP` that disarm traps, send `kill -TERM -- -$JP`, wait `0.2 s`, escalate to `kill -KILL -- -$JP` (killing both `cake_lpr_safe` and its non-`exec` `cake_lpr.bin` child!), `wait $JP`, log `END rc=$rc (sig $1)`, and exit `$rc`. Verified empirically in `/tmp/d6fix/test_setsid2.sh`: kills both child and grandchild and releases `/tmp/strc6_lean.lock` immediately.

### MAJOR

2. **[M1] Head-of-line lock starvation: `flock 8` is held continuously across `while busy; do sleep 30; done` for up to `MAXWAIT = 3600` s (`run_low_d6_candidate.sh:22-23`).**
   - *Evidence:* When host `virtio_balloon` inflates (`MemAvailable ≈ 2.8–2.9 GB`, `W=29` paused), a heavy D6 job (`need = 1200`, `memacct.py 2700`) fails `busy()` and sleeps up to `3600 s` while holding `/tmp/strc6_lean.lock`. Any concurrent `run_low_lean_candidate_v3.sh 600` (whose `MAXWAIT` is only `1500 s` and which would be admitted immediately in `MODE=RELAXED`) or `TINY=1` D6 job (`memacct_v2.py`) is starved into `LOCK_TIMEOUT (rc=75)`.
   - *Exact Fix:* Inside the wait loop, acquire `flock -w "$rem" 8`, check `busy 8>&- || break`, and if still busy call **`flock -u 8` BEFORE sleeping**, then re-acquire on the next iteration. Because admission (`busy` returning `1`) and job launch happen while still holding `flock 8`, atomic check-then-launch serialization (zero TOCTOU race) is 100% preserved while zero sleeping process holds the lock.

3. **[M2] Bash array-slice bug `${*:0:200}` on `LOCK_TIMEOUT` and `GATE_TIMEOUT` (`run_low_d6_candidate.sh:22-23`).**
   - *Evidence:* Verified in `/tmp/d6fix` Test 1: `${*:0:200}` slices positional parameters `0..199` (prepending `$0`, the script path, and performing **zero** character truncation), rather than taking a 200-character substring of `$*`.
   - *Exact Fix:* Move `C="$*"; C="${C:0:300}"` BEFORE `flock` (matching `run_low_lean_candidate_v3.sh:14`) and log `$C` on `LOCK_TIMEOUT`, `GATE_TIMEOUT`, `START`, and `END`.

4. **[M3] Unvalidated `MAXWAIT` causes false `rc=75` on garbage values and an infinite loop on floating-point `MAXWAIT`, plus `+29 s` sleep overshoot (`run_low_d6_candidate.sh:15, 22-23`).**
   - *Evidence:* Verified in `/tmp/d6fix` Tests 2 & 3: `MAXWAIT=abc` makes `flock -w abc 8` exit `64` (`EX_USAGE`), misreported as `LOCK_TIMEOUT` with retryable `rc=75`; `MAXWAIT=1.5` is accepted by `flock -w 1.5` (`rc=0`) and then causes `[ $(( $(date +%s) - T0 )) -ge "1.5" ]` to fail with `integer expression expected` (`rc=2`, falsy), looping forever! Also `sleep 30` overshoots `MAXWAIT` by up to `29 s` and runs an extra `busy()` after `MAXWAIT` has elapsed.
   - *Exact Fix:* Validate `[[ "$MAXWAIT" =~ ^[0-9]+$ ]] || { echo "MAXWAIT must be non-negative integer" >&2; exit 2; }` before `flock`, and compute `rem=$(( MAXWAIT - ($(date +%s) - T0) ))` and `s=$(( rem < 30 ? rem : 30 ))` on each loop iteration (preserving `MAXWAIT=0` single-poll behavior via a `first=1` flag).

5. **[M4] `TINY=1` signal trap sends `kill -$1 $TP`, reproducing `RLCHK6` N1 `SIGINT` startup-window hang (`run_low_d6_candidate.sh:29-31`).**
   - *Evidence:* Backgrounded `python3 .../tinycap.py ... &` starts with `SIGINT = SIG_IGN` in non-interactive bash until `tinycap.py:63` installs its handler (~30–80 ms). Sending `kill -INT $TP` during startup is ignored by the kernel, hanging `_tc` in `wait $TP`.
   - *Exact Fix:* Match `run_low_lean_candidate_v3.sh:28`: always send `kill -TERM $TP 2>/dev/null` inside `_tc`, and disarm `trap - TERM INT HUP` at the start of `_tc` to prevent duplicate `END` log entries on repeated signals.

### MINOR

6. **[m1] Missing command-presence validation (`[ "$#" -ge 1 ]`) before `flock` (`run_low_d6_candidate.sh:13`, inherited from `run_low_d5.sh:8`).**
   - *Fix:* Add `&& [ "$#" -ge 1 ]` to line 13 (`exit 2`, stderr) so a missing command fails fast without touching the lock or `$LOG`.
7. **[m2] Unchecked `mkdir -p /tmp/D6SAT`, unquoted `$LOG`/`$W`/`$MA`, `python3` without `-B`, and stale header comment (`run_low_d6_candidate.sh:12, 15-20, 22-24, 29-30, 34`).**
   - *Fix:* `mkdir -p /tmp/D6SAT || exit 70`; quote `"$LOG"`, `"$W"`, `"$MA"`; invoke `python3 -B` for uniform bytecode hygiene; fix line 12 comment (`Logs to /tmp/D6SAT/run_low_d6.log.`).
8. **[m3] Non-`exec` child processes inside heavy commands (`cake_lpr_safe:12` $\to$ `cake_lpr.bin`) require process-group kill (`setsid` + `kill -- -$JP`).**
   - *Fix:* Handled directly by the `setsid` + `_hc` fix in `B1` above (verified in `/tmp/d6fix/test_setsid2.sh`).
9. **[m4] Non-75 errors from `memacct.py`/`memacct_v2.py` silently spin in `busy()` (`run_low_d6_candidate.sh:20`, inherited from `run_low_d5.sh:15`).**
   - *Fix:* Acceptable fail-closed behavior (times out cleanly to `GATE_TIMEOUT rc=75` under fixed `MAXWAIT`); optionally capture `$?` and log `GATE_ERR` if `$grc -ne 0 && $grc -ne 75` (matching `run_low_lean_candidate_v3.sh:21`).

---

## (4) Exact Drop-In Reference Patch (`STRC6/d6sat/run_low_d6.sh`)

*(Provided strictly as reference inside this review; `run_low_d6_candidate.sh` was NOT edited.)*

```bash
#!/bin/bash
# run_low_d6.sh (fixed per STRC6/d6sat/RUNNER_REVIEW.md B1, M1-M4, m1-m4):
# Versioned copy of STRC6/run_low_d5.sh v5c for the Delta=6 SAT/LRAT/cake_lpr pipeline.
# Preserves exact gate logic (sched/memacct.py / memacct_v2.py untouched, W=29 busy() identical,
# disk >= 17 GiB, nice 19, oom_score_adj 1000, prlimit --as, tinycap.py for need <= 300).
# Logs to /tmp/D6SAT/run_low_d6.log (zero writes to d5_batch/ or /workspace).
# Shares flock /tmp/strc6_lean.lock with run_low_lean_candidate_v3.sh (never held during sleep,
# FD 8 closed on all children, clean pgrp signal cleanup, integer-validated MAXWAIT -> rc=75).
need=${1:?need}; shift
[[ "$need" =~ ^[1-9][0-9]*$ ]] && [ "$need" -ge 1 ] && [ "$need" -le 4000 ] && [ "$#" -ge 1 ] \
  || { echo "usage: $0 <need 1..4000> <cmd...>" >&2; exit 2; }
MAXWAIT=${MAXWAIT:-3600}
[[ "$MAXWAIT" =~ ^[0-9]+$ ]] || { echo "MAXWAIT must be a non-negative integer" >&2; exit 2; }
TINY=0; MARGIN=1500; [ "$need" -le 300 ] && { TINY=1; MARGIN=300; }
W=/workspace/research/TIERCcheck/certs_l8_sr21_le29_clean.log
LOG=/tmp/D6SAT/run_low_d6.log
mkdir -p /tmp/D6SAT || { echo "cannot mkdir /tmp/D6SAT" >&2; exit 70; }
C="$*"; C="${C:0:300}"; T0=$(date +%s)
busy(){ { [ $(( $(date +%s) - $(stat -c %Y "$W" 2>/dev/null || echo 0) )) -lt 150 ] && tail -c 600 "$W" | tail -1 | grep -q 'rc=75'; } && return 0
  [ $(df -BG --output=avail /workspace | tail -1 | tr -dc 0-9) -lt 17 ] && return 0
  pgrep -f 'v149_case.py|v149_c7case.py|l8split_cert.py l 7 ' >/dev/null && return 0
  MA=/workspace/research/sched/memacct.py; [ $TINY = 1 ] && MA=/workspace/research/sched/memacct_v2.py
  python3 -B "$MA" $((need+MARGIN)) -q >/dev/null || return 0; return 1; }
exec 8>>/tmp/strc6_lean.lock
first=1
while true; do
  if [ "$first" -eq 1 ]; then
    rem="$MAXWAIT"; first=0
  else
    rem=$(( MAXWAIT - ($(date +%s) - T0) ))
    [ "$rem" -le 0 ] && { echo "$(date '+%F %T %Z') GATE_TIMEOUT need=$need: $C" >> "$LOG"; exit 75; }
  fi
  flock -w "$rem" 8 || { echo "$(date '+%F %T %Z') LOCK_TIMEOUT need=$need: $C" >> "$LOG"; exit 75; }
  busy 8>&- || break
  flock -u 8
  rem=$(( MAXWAIT - ($(date +%s) - T0) ))
  [ "$rem" -le 0 ] && { echo "$(date '+%F %T %Z') GATE_TIMEOUT need=$need: $C" >> "$LOG"; exit 75; }
  s=$(( rem < 30 ? rem : 30 ))
  sleep "$s" 8>&- & SP=$!
  trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null; exit 143' TERM
  trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null; exit 130' INT
  trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null; exit 129' HUP
  wait $SP; trap - TERM INT HUP
done
echo "$(date '+%F %T %Z') START need=$need: $C" >> "$LOG"
AS=4294967296
if [[ " $* " == *"/bin/lean "* ]] && [[ " $* " =~ \ -M\ ([0-9]+)\  ]] && [ "${BASH_REMATCH[1]}" -le 3000 ]; then AS=12000000000; fi
if [ $TINY = 1 ]; then
  python3 -B /workspace/research/STRC6/tools/tinycap.py "$need" "$LOG" -- "$@" <&0 8>&- & TP=$!
  _tc(){ trap - TERM INT HUP; kill -TERM "$TP" 2>/dev/null; wait "$TP"; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
  trap '_tc TERM' TERM; trap '_tc INT' INT; trap '_tc HUP' HUP
  wait "$TP"; rc=$?; trap - TERM INT HUP
else
  setsid nice -n 19 bash -c 'echo 1000 > /proc/self/oom_score_adj; exec prlimit --as='"$AS"' "$@"' _ "$@" <&0 8>&- & JP=$!
  _hc(){ trap - TERM INT HUP; kill -TERM -- -"$JP" 2>/dev/null; sleep 0.2 8>&-; kill -KILL -- -"$JP" 2>/dev/null; wait "$JP" 2>/dev/null; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
  trap '_hc TERM' TERM; trap '_hc INT' INT; trap '_hc HUP' HUP
  wait "$JP"; rc=$?; trap - TERM INT HUP
fi
echo "$(date '+%F %T %Z') END rc=$rc: $C" >> "$LOG"; exit $rc
```

*(Recommended pre-deployment smoke tests on the patched `run_low_d6.sh`, isolated under `/tmp`: `bash -n`, invalid `need`/`MAXWAIT=abc`/`MAXWAIT=1.5`/no-cmd `rc=2`, `MAXWAIT=0` on held lock -> `LOCK_TIMEOUT rc=75` with truncated `$C`, `SIGTERM` during heavy child + grandchild -> immediate lock release + zero surviving child + `END (sig TERM)` logged, `SIGINT` on `TINY=1` -> clean exit.)*

Runner: NOT OK
