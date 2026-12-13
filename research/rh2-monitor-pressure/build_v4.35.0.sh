#!/bin/bash
# RH2 single-module compile (v4.35.0, Mathlib from hp_934_pr read-only): disk gate, global lock, ulimit -v, 1000 MiB RSS kill.
f=$1; m=$2; OUT=/var/tmp/rh2lean/out; mkdir -p $OUT/RH2
avail=$(df -B1 /workspace | awk 'NR==2{print $4}')
[ "$avail" -lt $((17*1024*1024*1024)) ] && { echo DISK_GATE_FAIL; exit 3; }
exec 9>/workspace/research/LEAN/.lock; flock -w 1800 9 || { echo LOCK_TIMEOUT; exit 75; }
exec 8>>/tmp/strc6_lean.lock; flock -w 1800 8 || { echo LOCK_TIMEOUT2; exit 75; }
P35=/workspace/hp_934_pr/lean/.lake/packages
LP=$OUT; for k in LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do LP=$LP:$P35/$k/.lake/build/lib/lean; done
S=$(date +%s)
timeout 1800 nice -n 10 bash -c "ulimit -v 25165824; exec \"\$0\" \"\$@\"" env OMP_NUM_THREADS=1 LEAN_PATH=$LP ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -j1 --root=/var/tmp/rh2lean/src -o $OUT/RH2/$m.olean "$f" > /var/tmp/rh2lean/last.out 2>&1 &
P=$!; peak=0
while kill -0 $P 2>/dev/null; do
  for q in $(pgrep -x lean); do grep -qF "$f" /proc/$q/cmdline 2>/dev/null || continue
    a=$(awk '/RssAnon/{print int($2/1024)}' /proc/$q/status 2>/dev/null); [ -n "$a" ] && [ "$a" -gt "$peak" ] && peak=$a
    [ -n "$a" ] && [ "$a" -gt 1000 ] && { echo "RSS_CAP_KILL $a MiB"; kill $q; }
  done; sleep 1
done
wait $P; rc=$?
cat /var/tmp/rh2lean/last.out
echo "LEANW exit=$rc elapsed=$(( $(date +%s)-S ))s peak_anon_rss=${peak}MiB"
