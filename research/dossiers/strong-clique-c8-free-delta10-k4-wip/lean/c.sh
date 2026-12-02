#!/bin/bash
# K4D10 Lean gate wrapper (native): memacct effective_free >= 0, then one Lean via run_low_lean_candidate_v3.sh. Oleans in /tmp/K4D10/olean.
# Usage: c.sh Module.Path   (e.g. LRATK2.Basic)
cd /workspace/research/STRC6/k4d10/lean/src
m=$1; f=${m//.//}.lean; o=/tmp/K4D10/olean/${m//.//}.olean; mkdir -p $(dirname $o)
while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting" >&2; sleep 30; done
echo "gate eff=$e ok $(date +%H:%M:%S) $m"
LEAN_PATH=/tmp/K4D10/olean$(cat /workspace/research/STRC6/k4d10/lean/mathlib_path.txt 2>/dev/null) /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} /home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
P=$!; ../hwm.sh $P; wait $P; rc=$?; cat /tmp/K4D10/$m.out; echo "rc=$rc $m"
