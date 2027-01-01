#!/usr/bin/env bash
# Fresh replay in an empty directory with existing pinned dependencies.
set -euo pipefail
umask 077
ulimit -c 0
if [[ ( $# != 1 && $# != 2 ) || ( $# == 2 && $2 != --sources ) || $1 != /* || -e $1 ]]; then
    echo 'usage: bash replay106.sh /absolute/new-scratch [--sources]' >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$scratch"
export TMPDIR=$scratch
mkdir gen
for driver in four104 four105 ledger105 reduced105 result106 weak106; do
    python3 -IB "$checks/$driver.py" > "gen/Ramsey${driver^}.lean"
done
python3 -IB "$checks/scope104.py" "$scratch/gen" --roots RamseyWeak106 > modules
if [[ ${2-} == --sources ]]; then
    echo "Source inspection only. No Lean build or axiom audit."
    wc -l modules
    echo 'Forbidden tokens in this import closure: 0'
    sha256sum modules gen/*.lean
    (cd "$checkout/lean" && sha256sum MathProofs/Erdos151/Ramsey{Census,Charge,Double,Gain}106.lean)
    exit 0
fi
test -n "$LEAN_PATH"
export LEAN_PATH="$scratch/olean:$LEAN_PATH"
LEAN106=$(command -v "${LEAN:-lean}")
test -x "$LEAN106"
export LEAN106
lean="$scratch/serial"
cat > "$lean" <<'EOF'
#!/usr/bin/env bash
set -eu
[[ $4 == -M && $5 == 24576 ]]
exec "$LEAN106" -M24576 "${@:1:3}" "${@:6}"
EOF
chmod 700 "$lean"
python3 -IB "$checks/build101.py" --checkout "$checkout/lean" --scratch "$scratch" \
    --gen "$scratch/gen" --workers 1 --lean "$lean" --list modules | tee build.out

named=(Erdos151.Census106.{below,censusBySize,census} Erdos151.census106
       Erdos151.Gain106.{overlap_sum,union_size,partners,total}
       Erdos151.Double106.Layout.{unique,five,hit,high,incompatible}
       Erdos151.MarkSums.{endpoint131_local,Price106.layout,Price106.heavy,endpoint132_local}
       Erdos151.Charge106.{charge,payment}
       Erdos151.Weak106.{no_low,limits,Limits.budget,estimates}
       Erdos151.MarkSums.{Accounts106.lower,Endpoint100.upper106,nineteen106,endpoint131_charged,endpoint131_two})
python3 -IB "$checks/audit101.py" --scratch "$scratch" --lean "$lean" --name Audit106 --roots RamseyWeak106 --list "modules" --named "$(IFS=,; echo "${named[*]}")" | tee audit.out
