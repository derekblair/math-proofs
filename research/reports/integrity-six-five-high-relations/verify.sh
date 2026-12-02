#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
c="$d/../integrity-six-five-five-relations"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
lake env lean --version
lake env lean --root="$d" -o "$t/HighShapeCatalogue.olean" "$d/HighShapeCatalogue.lean"
lake env lean --root="$d" -o "$t/SmallForwardOrders.olean" "$d/SmallForwardOrders.lean"
cd "$t"
cp "$d"/s*-orbit-masks.txt .
g++ -std=c++17 -O3 "$c/cut-generator.cpp" -o cut-generator
g++ -std=c++17 -O3 "$c/evaluate.cpp" -lgmpxx -lgmp -o evaluate
g++ -std=c++17 -O3 -I "$c" "$d/literal-with-chain.cpp" -o literal
python3 "$d/audit_shapes.py" >audit-shapes.txt
python3 "$d/audit_frontier.py" >frontier-audit.txt
shapes=(s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24)
printf '%s\n' "${shapes[@]}" | xargs -P 4 -n 1 bash "$c/batch-run.sh"
mkdir parts
for s in "${shapes[@]}"; do
 split -d -a 3 -l 200000 "unresolved-$s.txt" "parts/in-$s-"
done
find parts -maxdepth 1 -type f -name 'in-*' | sort >parts/manifest.txt
xargs -P 7 -n1 bash -c '
 p="$1"; base="${p##*/in-}"; s="${base%-*}";
 ./literal "$s" <"$p" >"parts/out-$base.txt"
' go <parts/manifest.txt
for s in "${shapes[@]}"; do cat parts/out-"$s"-*.txt >"witnesses-$s.txt"; done
python3 "$d/reconcile.py" >summary.txt
python3 "$d/audit_samples.py" >audit-chambers.txt
python3 "$d/audit_samples.py" witnesses >audit-witnesses.txt
sha256sum -c "$d/replay.sha256"
cat audit-shapes.txt frontier-audit.txt summary.txt audit-chambers.txt audit-witnesses.txt
