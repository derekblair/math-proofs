#!/bin/bash
# K4D10 Lean gate wrapper (native): memacct effective_free >= 0, then one Lean via run_low_lean_candidate_v3.sh. Oleans in /tmp/K4D10/olean.
# Non-SETUP builds use -DElab.async=false (VERDICT7 E7: async elaboration aborts with "failed to create thread" under leancap).
# Over-cap runs (VmHWM > CAP, default 1000 MiB) have their outputs deleted, are logged in notes/overcap.log and report rc=99 (E10).
# Exit status is 0 once Lean ran; the module result is the final "rc=N Module" line (0 ok, 99 over cap); callers check it.
# Usage: [RESUME=1] [NEED=MiB] [CAP=MiB] [SETUP=1] [KGL=1] [SRC=dir] [ODIR=dir] c.sh Module.Path
#   SETUP=1: Mathlib `module` file; writes /tmp/K4D10/setup/<mod>.setup.json (lean/tools/gen_setup.py, roots = $ODIR
#   + lean/notes/mlp.txt) and runs lean -DElab.async=false --setup=<json>.
#   KGL=1: also the Woodall (KGLow) oleans in $KGLO (default /tmp/K4D10/kglow_olean). They live in /tmp (oleans must not be on
#   /workspace); if missing, rebuild them from the persistent source copy lean/kglow_src with lean/kglow_rebuild.sh.
#   SRC/ODIR: source root and olean output dir (defaults lean/src and /tmp/K4D10/olean); used by kglow_rebuild.sh.
L=/workspace/research/STRC6/k4d10/lean
SRC=${SRC:-$L/src}; ODIR=${ODIR:-/tmp/K4D10/olean}; KGLO=${KGLO:-/tmp/K4D10/kglow_olean}
cd $SRC
m=$1; f=${m//.//}.lean; o=$ODIR/${m//.//}.olean; mkdir -p $(dirname $o)
# RESUME markers: k4d9 builds (ODIR = k4d9_olean) keep them in the non-volatile k4d9_markers (2026-12-03 box replacement); else /tmp
if [ -z "$DONE" ]; then if [ "$ODIR" = /workspace/research/STRC6/k4d9_olean ]; then DONE=/workspace/research/STRC6/k4d9_markers; else DONE=/tmp/K4D10/done; fi; fi
: # RESUME=1: skip modules already built OK (marker newer than the source) - restartable rebuild_all.sh
if [ -n "$RESUME" ] && [ -f $DONE/$m ] && [ -f $o ] && [ $DONE/$m -nt $f ]; then echo "resume: $m already built"; echo "rc=0 $m"; exit 0; fi
if [ -n "$KGL" ] && { [ ! -f $KGLO/KGLow/Woodall_Dirac.olean ] || [ ! -f $KGLO/KGLow/Staircase_Expand.olean ] || [ ! -f $KGLO/KGLow/Step5Bipartite_Sharp.olean ]; }; then
  echo "KGLow oleans missing in $KGLO: run $L/kglow_rebuild.sh first"; exit 2; fi
for try in 1 2 3; do
while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting" >&2; sleep 30; done
echo "gate eff=$e ok $(date +%H:%M:%S) $m"
LEANB=/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
if [ -n "$SETUP" ]; then
  mkdir -p /tmp/K4D10/setup; sj=/tmp/K4D10/setup/${m//./_}.setup.json
  python3 $L/tools/gen_setup.py --file $f --mod $m --out $sj --mlp $L/notes/mlp.txt --extra-olean-dir $ODIR ${KGL:+--extra-olean-dir $KGLO --src-root $L/kglow_src} --src-root . > /dev/null || { echo "setup failed"; exit 1; }
  /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} $LEANB -DElab.async=false --setup=$sj -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
else
  LEAN_PATH=$ODIR /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-700} $LEANB -DElab.async=false -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
fi
P=$!; hw=$($L/hwm.sh $P); wait $P; rc=$?
# environmental aborts (nondeterministic "INTERNAL PANIC: out of memory" / "failed to create thread" under leancap, see
# notes/overcap.log 2026-12-01 22:53): retry up to 3 times
if [ "$rc" -ne 0 ] && [ $try -lt 3 ] && rg -q "INTERNAL PANIC: out of memory|failed to create thread" /tmp/K4D10/$m.out; then
  echo "environmental abort (try $try): retrying $m"; continue; fi
echo "$hw"; cat /tmp/K4D10/$m.out; break
done
hv=${hw#VmHWM_MiB=}
if [ "$rc" -eq 0 ] && [ -n "$hv" ] && [ "$hv" -gt ${CAP:-1000} ]; then  # VERDICT7 E10: enforce the per-module cap
  rm -f ${o%.olean}.olean ${o%.olean}.olean.private ${o%.olean}.olean.server ${o%.olean}.ilean ${o%.olean}.ir ${o%.olean}.ir.sig
  echo "$(date '+%F %H:%M %Z') $m VmHWM $hv MiB > ${CAP:-1000} -> olean discarded ($(basename $0))" >> $L/notes/overcap.log; rc=99; fi
[ "$rc" -eq 0 ] && { mkdir -p $DONE; touch $DONE/$m; }
echo "rc=$rc $m"
