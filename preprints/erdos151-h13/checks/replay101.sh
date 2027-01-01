#!/usr/bin/env bash
# Kernel checks of tranche 101: the hand-written copy framework, the
# complete 19/40 stage and samples of the 25/67 stage.
#
# Needs the two stream directories of replay100.sh, a Lean 4.35.0 executable
# on PATH, and LEAN_PATH holding the manifest-pinned Mathlib objects of the
# dependencies followed by nothing else. Every lean call uses
# --trust=0 -j1 -t0 -M 24576 -DwarningAsError=true -DElab.async=false. No
# package is installed or fetched. No lower memory cap replaces -M24576.
# A run stopped by the lane cgroup is a failure to report, not to bypass.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 3 || $1 != /* || $2 != /* || $3 != /* || ! -d $1 || ! -d $2 || -e $3 ]]; then
    echo "usage: replay101.sh /prior/streams /data/streams /new/private/scratch" >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
prior=$1 data=$2 scratch=$3
mkdir "$scratch"
cd "$scratch"
export TMPDIR="$PWD"
: "${LEAN_PATH:?set LEAN_PATH to the pinned Mathlib objects and nothing else}"
export LEAN_PATH="$scratch/olean:$LEAN_PATH"
workers=${WORKERS:-2}
lean=${LEAN:-lean}   # the pinned 4.35.0 executable
[[ "$("$lean" --version)" == *"4.35.0"* ]] || { echo "need Lean 4.35.0" >&2; exit 2; }

# 1. The streams of replay100.sh, by digest.
(
    cd "$prior"
    sha256sum -c - <<'DIGESTS'
b1c4865b704ce8ddcf8eb7f7fbb4ac44de757633a1a7a6a88cc86496ececc07a  1940.cores
7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727  67.g
DIGESTS
)
(cd "$data" && sha256sum -c - <<'DIGESTS'
9c202aed5166f185c8563974a1bb64085b1002e365625b0b3edd629d020de401  19.codes
69bd6a23ca6086604623dd45b812db847e1c2c07fdadbcb94d32f7fb450677e0  25.codes
DIGESTS
)

# 2. The proposed copy proof as 37,614 modules, 415,051,762 bytes.
python3 -IB "$checks/stream100.py" "$data" "$prior" --write "$scratch/gen" 2>stream.log
tail -1 stream.log
(cd gen && ls | sed 's/\.lean$//' >../list-gen-all.txt)
[[ $(wc -l <list-gen-all.txt) == 37614 ]]

# 3. The hand-written framework of tranches 99 and 100 with its import closure.
roots=(RamseyGuard100 RamseyMap100 RamseySeed100 RamseySeed100Bridge RamseyFree99
       RamseySlots99 RamseyRank99 RamseyHigh99 RamseyPair99 RamseyModels99)
python3 -IB "$checks/closure101.py" --checkout "$checkout/lean" --list list-small.txt "${roots[@]}"
python3 -IB "$checks/build101.py" --scratch "$scratch" --gen "$scratch/gen" --lean "$lean" \
    --checkout "$checkout/lean" --workers "$workers" --list list-small.txt >build-small.out

# 4. The 19/40 numbered tables (173 modules) and one interval page as a
#    measurement. The remaining 943 pages at 19/40 and the 25/67 stage are
#    out of reach of a lane run; see tranche101-lean.log for the costs.
grep -E '^RamseyMid100' list-gen-all.txt >list-midpages.txt
printf '%s\n' RamseyVia100Q15E25P0N0 >list-mid-sample.txt
python3 -IB "$checks/build101.py" --scratch "$scratch" --gen "$scratch/gen" --lean "$lean" \
    --checkout "$checkout/lean" --workers "$workers" --list list-midpages.txt >build-mid.out
python3 -IB "$checks/build101.py" --scratch "$scratch" --gen "$scratch/gen" --lean "$lean" \
    --checkout "$checkout/lean" --workers 1 --list list-mid-sample.txt >build-mid-sample.out

# 5. Axiom audit of everything built: every module is imported, named
#    declarations are printed, and collectAxioms runs on every constant.
map="Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Map100"
find "$scratch/olean" -name '*.olean' | sed 's|.*/||; s/\.olean$//' | sort >audit-all.txt
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name Audit101All \
    --roots RamseySeed100Bridge,RamseyGuard100,RamseyMap100,RamseyVia100Q15E25P0N0 \
    --list audit-all.txt --named "Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Guard100.copy,\
$map.part,$map.join,$map.finish,$map.single,$map.merge,$map.each,\
Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99.restore,Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99.assemble,\
Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99.copy,Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99.inner_known,\
Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99.middle_known,\
Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Seed100.covered14_23,\
Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Seed100.known_inputs,\
Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Seed100.of_images,\
Erdos151.Window96.high_copy_of_stages,Erdos151.Window96.noHigh_of_stages,Erdos151.Window96.Pair99.hall,\
Erdos151.Models99.classify,Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Free99.copy,\
$map.q15e25x0p0,$map.q15e25x0p11,$map.numbered,$map.middle"
sha256sum build-small.out build-mid.out build-mid-sample.out audit/Audit101All.log
