#!/usr/bin/env bash
# Fresh replay in an empty directory with existing pinned dependencies.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 2 || $1 != /* || -e $1 || ! -s $2 ]]; then
    echo 'usage: bash replay104.sh /absolute/new-scratch path/to/67.g' >&2
    exit 2
fi
test -n "$LEAN_PATH"
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
graphs=$(realpath "$2")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$scratch"
export TMPDIR=$scratch LEAN_PATH="$scratch/olean:$LEAN_PATH"
LEAN104=$(command -v "${LEAN:-lean}")
test -x "$LEAN104"
export LEAN104
lean="$scratch/serial"
cat > "$lean" <<'EOF'
#!/usr/bin/env bash
set -eu
[[ $4 == -M && $5 == 24576 ]]
exec "$LEAN104" -M24576 "${@:1:3}" "${@:6}"
EOF
chmod 700 "$lean"
mkdir gen
python3 -IB "$checks/paint104.py" "$graphs" "$scratch/gen" | tee cut.log
python3 -IB "$checks/page104.py" "$graphs" "$scratch/gen" | tee page.log
python3 -IB "$checks/four104.py" > gen/RamseyFour104.lean
python3 -IB "$checks/scope104.py" "$scratch/gen" > modules
python3 -IB "$checks/build101.py" --checkout "$checkout/lean" --scratch "$scratch" \
    --gen "$scratch/gen" --workers 1 --lean "$lean" --list modules | tee build.out

row=Erdos151.ActiveCuts.RowMasks
map=$row.CutSearch.PackedCuts.Local.Last.Map100
named=("$row.Color104."{of_masks,append,blocked_eq,matrix_eq,certify} "$map."{rows,map,sigs,nonzero,paint,cut}192000
       "$row.Paint104."{meet,sound,spoke}
       Erdos151.CutFloor104.{many,at130,census,first,next_cut,census_of_stages,six_of_stages}
       Erdos151.Contact104.{top,budget,Budget.profiles,bounded,of_stages}
       Erdos151.Parity104.{split,count,no_low,degrees} Erdos151.Hot104.{small,cases132}
       Erdos151.MarkSums.{sparse104,nineteen104,endpoint131,endpoint132})
named+=("$row.Columns104."{union,eval,correct})
for i in {613272..613284}; do
    named+=("$map."{rows,map,sigs,paint,ordinary,cut}"$i")
done
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name Audit104 \
    --roots RamseyColor104 --list modules --named "$(IFS=,; echo "${named[*]}")" | tee audit.out
