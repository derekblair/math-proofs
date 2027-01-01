#!/usr/bin/env bash
# A fresh, isolated replay of the bounded part of tranche 103.
# No full 19/40 or 25/67 stage. No package installation or fetch.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 3 || $1 != /* || -e $1 || ! -d $2 || ! -d $3 ]]; then
    echo 'usage: bash replay103.sh /absolute/new-scratch prior-dir codes-dir' >&2
    exit 2
fi
# LEAN_PATH contains the existing manifest dependencies.
test -n "$LEAN_PATH"
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
prior=$(realpath "$2")
codes=$(realpath "$3")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$scratch"
export TMPDIR=$scratch LEAN_PATH="$scratch/olean:$LEAN_PATH"
LEAN103=$(command -v "${LEAN:-lean}")
export LEAN103
test -x "$LEAN103"
# The shared 101 drivers pass the cap as two arguments. Preserve its value.
lean="$scratch/serial"
cat > "$lean" <<'EOF'
#!/usr/bin/env bash
set -eu
[[ $4 == -M && $5 == 24576 ]]
exec "$LEAN103" -M24576 "${@:1:3}" "${@:6}"
EOF
chmod 700 "$lean"
mkdir gen
python3 -IB "$checks/color103.py" "$prior" --smoke "$scratch/gen/RamseySmoke103.lean" \
    --layouts "$scratch/gen/RamseyLayouts103.lean" > pages.log
python3 -IB "$checks/stream100.py" "$codes" "$prior" --module RamseyCopy100 \
    > RamseyCopy100.lean 2> default.out
grep -Fx 'modules 37614 bytes 415051762 sha256(stem+LF+source) 246e10f15415cd3452f41753bc6d35b52a948656c0dd726cc31576886efd747e' default.out
for script in seed100 contact100 endpoint100 linked103; do
    python3 -IB "$checks/$script.py" > "$script.log"
done
python3 -IB "$checks/focus103.py" "$scratch/RamseyCopy100.lean" "$scratch/gen" > focus.log
python3 -IB "$checks/integer103.py" "$scratch/gen" > integer.log
roots=(RamseyGuard100 RamseyMap100 RamseyFree99 RamseySlots99 RamseyRank99
       RamseyHigh99 RamseyPair99 RamseyModels99 RamseyColor103 RamseyMass103 RamseyParity103
       RamseyInteger103 RamseyShortDual RamseyRemaining RamseyFullPartners
       RamseyActiveFloors RamseyLinks RamseyTwoMasks RamseyPackFourteen)
python3 -IB "$checks/closure101.py" --checkout "$checkout/lean" --list core \
    "${roots[@]}" > closure.log
sed 's/^MathProofs.Erdos151.//' core > modules
for path in gen/*.lean; do basename "$path" .lean; done | LC_ALL=C sort >> modules
while read -r stem; do
    src="gen/$stem.lean"
    if [[ ! -f $src ]]; then src="$checkout/lean/MathProofs/Erdos151/$stem.lean"; fi
    test -s "$src"
    if grep -nEw 'sorry|sorryAx|admit|native_decide' "$src"; then exit 1; fi
done < modules
python3 -IB "$checks/build101.py" --checkout "$checkout/lean" --scratch "$scratch" \
    --gen "$scratch/gen" --workers 1 --lean "$lean" --list modules | tee build.out

row=Erdos151.ActiveCuts.RowMasks
cuts=$row.CutSearch
packed=$cuts.PackedCuts
map=$packed.Local.Last.Map100
marks=Erdos151.MarkSums
contact=Erdos151.Contact100
integer=Erdos151.Integer103
named=("$row.Color103."{topBit_testBit,grow_spec,sort_spec,noClique_sound,maskFun_eq,spokeCheck_of_list,spokeCheck_of_lists}
       "$cuts.Positive97.Guard100.copy" "$map."{part,cut0,rejectPair,rejectZero,rejectWide}
       "$map.layout"{32502,101906,144119,177475,179356}
       "$map."{stagesOfBranches,copy67OfStages} Erdos151.CutFloor103.{at_degree,mass260,of_stages}
       "$marks.Copy67."{of_cover,of_tests_and_floor,cuts_of_floor,lower_of_floors,unique_of_floors}
       "$contact."{lower,upper,no_copy,lift_floor,of_copy67_and_floors,of_census}
       Erdos151.Parity103.{degrees,labels} "$marks."{Endpoint99.reduce_of_floors,Endpoint100.reduce_of_floors} "$marks.Endpoint99.size" "$marks.Endpoint100."{partition,incompatible,reduce_of_endpoint99}
       "$marks."{WalkDeficit.around,loss130_of_floors,Sparse130.reduce_of_floors,Sparse130.reduce_of_active}
       "$marks.Contacts103."{impossible,reduce} "$integer."{cases_row,impossible} "$packed.covered"{9_7,6_4,10_13,11_17})
for path in gen/RamseyInteger103G*.lean; do
    named+=("$(awk '/^namespace / {print $2}' "$path").exclude")
done
while read -r decl; do named+=("$packed.Local.Last.Seed100.$decl"); done \
    < <(awk '/^theorem / {print $2}' gen/RamseySeedBands103.lean)
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name Audit103 \
    --roots RamseyColor103 --list modules --named "$(IFS=,; echo "${named[*]}")" | tee audit.out
