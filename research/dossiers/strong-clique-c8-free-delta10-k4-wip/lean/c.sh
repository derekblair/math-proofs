#!/bin/bash
# K4D10 Lean gate wrapper (native): memacct effective_free >= 0, then one Lean via run_low_lean_candidate_v3.sh. Oleans in /tmp/K4D10/olean.
# KGL=1: also KGLow oleans (snapshot copy of /tmp/KGLOW/olean in /tmp/K4D10/kglow_olean).
# Usage: [NEED=MiB] [SETUP=1] [KGL=1] c.sh Module.Path
#   SETUP=1: Mathlib `module` file; writes /tmp/K4D10/setup/<mod>.setup.json (lean/tools/gen_setup.py, roots = /tmp/K4D10/olean
#   + lean/notes/mlp.txt) and runs lean -DElab.async=false --setup=<json>.
cd /workspace/research/STRC6/k4d10/lean/src
m=$1; f=${m//.//}.lean; o=/tmp/K4D10/olean/${m//.//}.olean; mkdir -p $(dirname $o)
while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting" >&2; sleep 30; done
echo "gate eff=$e ok $(date +%H:%M:%S) $m"
LEANB=/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
if [ -n "$SETUP" ]; then
  mkdir -p /tmp/K4D10/setup; sj=/tmp/K4D10/setup/${m//./_}.setup.json
  python3 ../tools/gen_setup.py --file $f --mod $m --out $sj --mlp ../notes/mlp.txt --extra-olean-dir /tmp/K4D10/olean ${KGL:+--extra-olean-dir /tmp/K4D10/kglow_olean --src-root /workspace/k4d10_pr/research/dossiers/strong-clique-c2k-free-general-k-4k-woodall-lean/lean} --src-root . > /dev/null || { echo "setup failed"; exit 1; }
  /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} $LEANB -DElab.async=false --setup=$sj -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
else
  LEAN_PATH=/tmp/K4D10/olean /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} $LEANB -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
fi
P=$!; ../hwm.sh $P; wait $P; rc=$?; cat /tmp/K4D10/$m.out; echo "rc=$rc $m"
