#!/bin/bash
# [WIDE] compile one module to an olean under /var/tmp/wide/l52 (v4.33.1 via formal-conjectures).
# usage: leanmod.sh <src.lean> <ModName>   (olean -> /var/tmp/wide/l52/P52/<ModName>.olean)
f=$1; m=$2; [ -f "$f" ] || { echo "no file"; exit 2; }
avail=$(df -B1 /workspace | awk 'NR==2{print $4}')
if [ "$avail" -lt $((17*1024*1024*1024)) ]; then echo "DISK_GATE_FAIL avail=$((avail/1024/1024)) MiB"; exit 3; fi
exec 9>/workspace/research/LEAN/.lock; flock -w 1800 9 || { echo LOCK_TIMEOUT; exit 75; }
exec 8>>/tmp/strc6_lean.lock; flock -w 1800 8 || { echo LOCK_TIMEOUT2; exit 75; }
cd /workspace/conjectures/formal-conjectures
S=$(date +%s)
timeout 1800 nice -n 10 env OMP_NUM_THREADS=1 lake env bash -c "ulimit -v 25165824; LEAN_PATH=\$LEAN_PATH:/var/tmp/rh2lean/out33 lean -j1 --root=/var/tmp/rh2lean/src -o /var/tmp/rh2lean/out33/RH2/$m.olean $f" > /var/tmp/rh2lean/last33.out 2>&1 &
P=$!; peak=0
while kill -0 $P 2>/dev/null; do
  for q in $(pgrep -x lean); do grep -qF "$f" /proc/$q/cmdline 2>/dev/null || continue;
    a=$(awk '/RssAnon/{print int($2/1024)}' /proc/$q/status 2>/dev/null); [ -n "$a" ] && [ "$a" -gt "$peak" ] && peak=$a
    [ -n "$a" ] && [ "$a" -gt 1000 ] && { echo "RSS_CAP_KILL $a MiB"; kill $q; }
  done; sleep 1
done
wait $P; rc=$?
cat /var/tmp/rh2lean/last33.out
echo "LEANW exit=$rc elapsed=$(( $(date +%s)-S ))s peak_anon=${peak}MiB"
