#!/usr/bin/env bash
# Fresh replay in an empty directory with existing pinned dependencies.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 1 || $1 != /* || -e $1 ]]; then
    echo 'usage: bash replay105.sh /absolute/new-scratch' >&2
    exit 2
fi
test -n "$LEAN_PATH"
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$scratch"
export TMPDIR=$scratch LEAN_PATH="$scratch/olean:$LEAN_PATH"
LEAN105=$(command -v "${LEAN:-lean}")
test -x "$LEAN105"
export LEAN105
lean="$scratch/serial"
cat > "$lean" <<'EOF'
#!/usr/bin/env bash
set -eu
[[ $4 == -M && $5 == 24576 ]]
exec "$LEAN105" -M24576 "${@:1:3}" "${@:6}"
EOF
chmod 700 "$lean"
mkdir gen
for driver in four104 four105 ledger105 reduced105; do
    python3 -IB "$checks/$driver.py" > "gen/Ramsey${driver^}.lean"
done
python3 -IB "$checks/scope104.py" "$scratch/gen" --roots RamseyReduced105 > modules
python3 -IB "$checks/build101.py" --checkout "$checkout/lean" --scratch "$scratch" \
    --gen "$scratch/gen" --workers 1 --lean "$lean" --list modules | tee build.out

mod=Erdos151.ActiveCuts.RowMasks.CutSearch
named=(Erdos151.Contact105.{full,both,charge,geometry} Erdos151.Hot105.{pair_bound,double_mass,load_twice,private_load,no_rigid,order26,charged,many}
       "$mod.Tie105."{transport,assemble,middle_known,copy,part,join,finish})
named+=(Erdos151.Loss105.{bound,Bound.neighbor,Bound.charge,Bound.inside,Bound.budget} Erdos151.Spare105.{contacts,small_mass} Erdos151.Upper105.{reserved_card,labels,upper,estimates} Erdos151.{tied105,copy105,census105,Contact105.bounded,Contact105.of_stages,MarkSums.sparse105,MarkSums.Endpoint100.upper105,MarkSums.endpoint131_105,MarkSums.endpoint132_105})
named+=(Erdos151.MarkSums.Ledger105.{additive,identity,account,lower} Erdos151.MarkSums.{endpoint131_total,endpoint132_four})
named+=(Erdos151.Loads105.{demand,Demand.supply,Demand.range,Demand.tight,Demand.clean,Demand.load_eq,Demand.impossible,tight67,at129,either} Erdos151.{Fans105.impossible,MarkSums.unique105,Contact105.two_floors})
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name Audit105 --roots RamseyTie105 --list "modules" --named "$(IFS=,; echo "${named[*]}")" | tee audit.out
