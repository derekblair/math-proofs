#!/bin/bash
# Run lean/rebuild_all.sh from EMPTY olean dirs on a fresh copy of the dossier, in a private mount namespace (unshare -rm), so the
# shipped tree (/workspace/research/STRC6/k4d10, /tmp/K4D10) is untouched (VERDICT7 scratch rebuild; native, Neon review pending).
# Inside the namespace SCRATCH/k4d10 is bind-mounted at /workspace/research/STRC6/k4d10 and SCRATCH/tmpK4D10 (empty at first) at
# /tmp/K4D10; everything else (toolchain, Mathlib, /tmp/KGEN, memacct gate, runner, the shared Lean lock) is the host's.
# Restartable: re-run with the same SCRATCH; RESUME=1 skips modules already built OK (markers in /tmp/K4D10/done).
# Usage: rebuild_scratch.sh SCRATCH [GIT_CLONE [REV]]  -- first run copies the dossier from `git archive REV` (default: the PR clone
#        /workspace/k4d10_pr at HEAD), i.e. exactly the committed files. Log: SCRATCH/rebuild_all.log.
set -e
S=$(realpath -m $1); G=${2:-/workspace/k4d10_pr}; REV=${3:-HEAD}; DS=research/dossiers/strong-clique-c8-free-delta10-k4-wip
mkdir -p $S/tmpK4D10
if [ ! -f $S/k4d10/.copied ]; then
  rm -rf $S/k4d10.part; mkdir -p $S/k4d10.part
  git -C $G archive $REV $DS | tar -x -C $S/k4d10.part --strip-components=3
  git -C $G rev-parse $REV > $S/k4d10.part/.copied; rm -rf $S/k4d10; mv $S/k4d10.part $S/k4d10
fi
echo "=== $(date '+%F %T %Z') start (rev $(cat $S/k4d10/.copied))" >> $S/rebuild_all.log
rc=0; unshare -rm bash -c "mount --bind $S/k4d10 /workspace/research/STRC6/k4d10 && mount --bind $S/tmpK4D10 /tmp/K4D10 &&
  cd /workspace/research/STRC6/k4d10/lean && RESUME=1 ./rebuild_all.sh" >> $S/rebuild_all.log 2>&1 || rc=$?
 echo "=== $(date '+%F %T %Z') exit $rc" >> $S/rebuild_all.log; exit $rc
