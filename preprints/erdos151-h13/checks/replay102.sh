#!/usr/bin/env bash
# Kernel checks of tranche 102: the colour-bounded spoke search with its
# soundness proof and its implication for `spokeCheck`, plus the framework
# closure of tranche 101 as far as it was rebuilt here.
#
# Needs LEAN_PATH set to the manifest-pinned Mathlib objects followed by
# nothing else, a Lean 4.35.0 executable on PATH, and a new private
# scratch directory outside the checkout. Every lean call uses
# --trust=0 -j1 -t0 -M24576 -DwarningAsError=true -DElab.async=false.
# One worker throughout. No package is installed or fetched. No lower
# memory cap replaces -M24576. A run stopped by the lane cgroup is a
# failure to report, not to bypass.
#
#   bash replay102.sh /new/private/scratch /prior/streams/67.g
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 2 || $1 != /* || ! -d $2 || -e $1 ]]; then
    echo "usage: replay102.sh /new/private/scratch /prior/streams" >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$1 prior=$2
mkdir "$scratch"
cd "$scratch"
export TMPDIR="$PWD"
: "${LEAN_PATH:?set LEAN_PATH to the pinned Mathlib objects and nothing else}"
export LEAN_PATH="$scratch/olean:$LEAN_PATH"
lean=${LEAN:-lean}
[[ "$("$lean" --version)" == *"4.35.0"* ]] || { echo "need Lean 4.35.0" >&2; exit 2; }
build=(python3 -IB "$checks/build101.py" --scratch "$scratch" --checkout "$checkout/lean" --lean "$lean" --workers 1)

# 1. The hand-written framework of tranches 99 and 100 without the Seed100
#    blocks: the import closure of the ten roots minus the Seed100 modules.
#    Tranche 102 built the first 159 of these 189 modules; see the log.
roots=(RamseyGuard100 RamseyMap100 RamseySeed100 RamseySeed100Bridge RamseyFree99
       RamseySlots99 RamseyRank99 RamseyHigh99 RamseyPair99 RamseyModels99)
python3 -IB "$checks/closure101.py" --checkout "$checkout/lean" --list list-all.txt "${roots[@]}" >closure.txt
grep -v 'Seed100' list-all.txt >list-framework.txt
"${build[@]}" --list list-framework.txt >build-framework.out

# 2. The colour-bounded search: definitions, soundness and the implication
#    for spokeCheck. One small module that imports RamseySpokeBound only.
"${build[@]}" RamseyColor102 >build-color.out

# 3. Axiom audit of the new module: every constant against the three
#    standard axioms, and the axioms of the named declarations.
printf '%s\n' RamseyColor102 >list-color.txt
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name Audit102Color \
    --roots RamseyColor102 --list list-color.txt --named "Erdos151.ActiveCuts.RowMasks.Color102.spokeCheck_of_color,\
Erdos151.ActiveCuts.RowMasks.Color102.noClique_sound,Erdos151.ActiveCuts.RowMasks.Color102.excludes_of_noPack"

# 4. External node counts of the three searches on the first cut page and a
#    stride sample of the tables. Pure Python; no Lean.
(cd "$checks" && python3 -IB color102.py "$prior/67.g" --page 0 --stride 12000 >"$scratch/nodes.log")
tail -3 "$scratch/nodes.log"
sha256sum build-framework.out build-color.out audit/Audit102Color.log nodes.log
