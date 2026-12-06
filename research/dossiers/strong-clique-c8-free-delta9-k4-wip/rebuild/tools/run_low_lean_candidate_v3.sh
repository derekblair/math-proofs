#!/bin/bash
# CANDIDATE v3 = v2 + STRC6/RLCHK6.md N1,N6 (INT/HUP forwarded as TERM; sleep-trap exit codes; FD 8 closed for gate). v1/v2 kept.
# v2: fixes STRC6/RLCHK5.md B1,B4,m3,m5.
# Approved by the orchestrating agent 2026-11-29 02:14 PST (pending Dee's own confirmation). Used ONLY for STRC6 Lean compiles;
# run_low_d5.sh, memacct.py, memacct_v2.py and W=29's gate are unchanged.
# Usage: run_low_lean_candidate_v3.sh NEED_ANON_MB(100..1000) /path/to/bin/lean ARGS...
# Under flock -w MAXWAIT: poll sched/memacct_lean_candidate_v2.py ONCE per 20 s (rc 0 admit / 75 wait / other = error exit),
# then run lean under tools/leancap_candidate_v2.py with the admitted MODE (relaxed|parity). Signals are forwarded (RLCHK2/3 trap).
need=${1:?need}; shift
[[ "$need" =~ ^[1-9][0-9]*$ ]] && [ "$need" -ge 100 ] && [ "$need" -le 1000 ] && [ "$#" -ge 1 ] && [ "$(basename -- "$1")" = lean ] \
  || { echo "usage: $0 <need 100..1000> /path/to/lean args..." >&2; exit 2; }
LOG=/workspace/research/STRC6/run_low_lean.log; MAXWAIT=${MAXWAIT:-1500}
G=/workspace/research/sched/memacct_lean_candidate_v3.py; C=/workspace/research/STRC6/tools/leancap_candidate_v3.py
CMD="$*"; CMD="${CMD:0:300}"
exec 8>>/tmp/strc6_lean.lock
flock -w "$MAXWAIT" 8 || { echo "$(date '+%F %T %Z') LOCK_TIMEOUT need=$need: $CMD" >> "$LOG"; exit 75; }
t0=$(date +%s)
while true; do
  gate_out=$(python3 -B "$G" "$need" -q 2>&1 8>&-); grc=$?
  [ "$grc" -eq 0 ] && break
  [ "$grc" -ne 75 ] && { echo "$(date '+%F %T %Z') GATE_ERR rc=$grc [$gate_out]: $CMD" >> "$LOG"; exit "$grc"; }
  [ $(( $(date +%s) - t0 )) -ge "$MAXWAIT" ] && { echo "$(date '+%F %T %Z') GATE_TIMEOUT need=$need [$(echo "$gate_out"|tail -1)]: $CMD" >> "$LOG"; exit 75; }
  sleep 20 8>&- & SP=$!; trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null; exit 143' TERM; trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null; exit 130' INT; trap 'kill $SP 2>/dev/null; wait $SP 2>/dev/null; exit 129' HUP; wait $SP; trap - TERM INT HUP
done
case "$gate_out" in *MODE=RELAXED*) MODE=relaxed;; *MODE=W29_PARITY*) MODE=parity;; *) echo "$(date '+%F %T %Z') GATE_NOMODE [$gate_out]: $CMD" >> "$LOG"; exit 70;; esac
echo "$(date '+%F %T %Z') START need_anon=$need mode=$MODE gate=[$(echo "$gate_out"|tail -1)]: $CMD" >> "$LOG"
python3 -B "$C" "$need" "$LOG" "$MODE" -- "$@" <&0 8>&- & TP=$!
_tc(){ kill -TERM $TP 2>/dev/null;   # N1: background python starts with SIGINT ignored, so always forward TERM
  wait $TP; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $CMD" >> "$LOG"; exit $rc; }
trap '_tc TERM' TERM; trap '_tc INT' INT; trap '_tc HUP' HUP
wait $TP; rc=$?; trap - TERM INT HUP
echo "$(date '+%F %T %Z') END rc=$rc: $CMD" >> "$LOG"; exit $rc
