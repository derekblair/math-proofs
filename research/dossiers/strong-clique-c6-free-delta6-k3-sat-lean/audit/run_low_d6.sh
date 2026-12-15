#!/bin/bash
# run_low_d6.sh (2026-11-30) = run_low_d6_candidate_v2.sh + RUNNER_REVIEW2.md section 5 hardening diff (N1, N2, m2-m4) verbatim; m1 chmod 0755.
# run_low_d6.sh (fixed per STRC6/d6sat/RUNNER_REVIEW.md B1, M1-M4, m1-m4):
# Versioned copy of STRC6/run_low_d5.sh v5c for the Delta=6 SAT/LRAT/cake_lpr pipeline.
# Preserves exact gate logic (sched/memacct.py / memacct_v2.py untouched, W=29 busy() identical,
# disk >= 17 GiB, nice 19, oom_score_adj 1000, prlimit --as, tinycap.py for need <= 300).
# Logs to /tmp/D6SAT/run_low_d6.log (zero writes to d5_batch/ or /workspace).
# Shares flock /tmp/strc6_lean.lock with run_low_lean_candidate_v3.sh (never held during sleep,
# FD 8 closed on all children, clean pgrp signal cleanup, integer-validated MAXWAIT -> rc=75).
set +m
[ "$#" -ge 2 ] || { echo "usage: $0 <need 1..4000> <cmd...>" >&2; exit 2; }
need=$1; shift
[[ "$need" =~ ^[1-9][0-9]*$ ]] && [ "$need" -ge 1 ] && [ "$need" -le 4000 ] && [ "$#" -ge 1 ] \
  || { echo "usage: $0 <need 1..4000> <cmd...>" >&2; exit 2; }
MAXWAIT=${MAXWAIT:-3600}
[[ "$MAXWAIT" =~ ^(0|[1-9][0-9]*)$ ]] || { echo "MAXWAIT must be a non-negative integer" >&2; exit 2; }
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
  _tc(){ trap '' TERM INT HUP; kill -TERM "$TP" 2>/dev/null; wait "$TP"; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
  trap '_tc TERM' TERM; trap '_tc INT' INT; trap '_tc HUP' HUP
  wait "$TP"; rc=$?; trap - TERM INT HUP
else
  setsid nice -n 19 bash -c 'echo 1000 > /proc/self/oom_score_adj; exec prlimit --as='"$AS"' "$@"' _ "$@" <&0 8>&- & JP=$!
  _hc(){ trap '' TERM INT HUP; kill -TERM -- -"$JP" "$JP" 2>/dev/null; sleep 0.2 8>&-; kill -KILL -- -"$JP" "$JP" 2>/dev/null; wait "$JP" 2>/dev/null; rc=$?; echo "$(date '+%F %T %Z') END rc=$rc (sig $1): $C" >> "$LOG"; exit $rc; }
  trap '_hc TERM' TERM; trap '_hc INT' INT; trap '_hc HUP' HUP
  wait "$JP"; rc=$?; trap - TERM INT HUP
fi
echo "$(date '+%F %T %Z') END rc=$rc: $C" >> "$LOG"; exit $rc
