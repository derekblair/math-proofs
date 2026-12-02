#!/bin/bash
# K4D10 Lean gate wrapper (native): memacct effective_free >= 0, then one Lean via run_low_lean_candidate_v3.sh. Oleans in /tmp/K4D10/olean.
# Usage: [NEED=MiB] [SETUP=1] [KGL=1] [SRC=dir] [ODIR=dir] c.sh Module.Path
#   SETUP=1: Mathlib `module` file; writes /tmp/K4D10/setup/<mod>.setup.json (lean/tools/gen_setup.py, roots = $ODIR
#   + lean/notes/mlp.txt) and runs lean -DElab.async=false --setup=<json>.
#   KGL=1: also the Woodall (KGLow) oleans in $KGLO (default /tmp/K4D10/kglow_olean). They live in /tmp (oleans must not be on
#   /workspace); if missing, rebuild them from the persistent source copy lean/kglow_src with lean/kglow_rebuild.sh.
#   SRC/ODIR: source root and olean output dir (defaults lean/src and /tmp/K4D10/olean); used by kglow_rebuild.sh.
L=/workspace/research/STRC6/k4d10/lean
SRC=${SRC:-$L/src}; ODIR=${ODIR:-/tmp/K4D10/olean}; KGLO=${KGLO:-/tmp/K4D10/kglow_olean}
cd $SRC
m=$1; f=${m//.//}.lean; o=$ODIR/${m//.//}.olean; mkdir -p $(dirname $o)
if [ -n "$KGL" ] && [ ! -f $KGLO/KGLow/Woodall_Dirac.olean ]; then
  echo "KGLow oleans missing in $KGLO: run $L/kglow_rebuild.sh first"; exit 2; fi
while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting" >&2; sleep 30; done
echo "gate eff=$e ok $(date +%H:%M:%S) $m"
LEANB=/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
if [ -n "$SETUP" ]; then
  mkdir -p /tmp/K4D10/setup; sj=/tmp/K4D10/setup/${m//./_}.setup.json
  python3 $L/tools/gen_setup.py --file $f --mod $m --out $sj --mlp $L/notes/mlp.txt --extra-olean-dir $ODIR ${KGL:+--extra-olean-dir $KGLO --src-root $L/kglow_src} ${KGN:+--extra-olean-dir /tmp/KGEN/olean --src-root /workspace/research/STRC6/kgen/src} --src-root . > /dev/null || { echo "setup failed"; exit 1; }
  /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} $LEANB -DElab.async=false --setup=$sj -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
else
  LEAN_PATH=$ODIR /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} $LEANB -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
fi
P=$!; $L/hwm.sh $P; wait $P; rc=$?; cat /tmp/K4D10/$m.out; echo "rc=$rc $m"
