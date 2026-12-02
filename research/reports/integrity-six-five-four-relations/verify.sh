#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
lake env lean --version
lake env lean --root="$d" -o "$t/FourShapeCatalogue.olean" "$d/FourShapeCatalogue.lean"
cd "$t"
cp "$d"/*-orbit-masks.txt .
g++ -std=c++17 -O3 "$d/generator.cpp" -o generator
g++ -std=c++17 -O3 "$d/cut-generator.cpp" -o cut-generator
g++ -std=c++17 -O3 "$d/evaluate.cpp" -lgmpxx -lgmp -o evaluate
g++ -std=c++17 -O3 "$d/literal.cpp" -o literal
python3 "$d/audit_shapes.py" >audit-shapes.txt
python3 "$d/audit_frontier.py" >frontier-audit.txt
python3 "$d/audit_cuts.py" >audit-cut.txt
shapes=(star4 kfork starext chainpair square path5)
pids=()
for s in "${shapes[@]}"; do
 bash "$d/cut-run.sh" "$s" &
 pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
pids=()
for s in "${shapes[@]}"; do
 split -d -a 2 -l 125000 "cut-unresolved-$s.txt" "in-$s-"
 for p in "in-$s-"*; do
  ./literal "$s" <"$p" >"out-$s-${p##*-}" &
  pids+=("$!")
 done
done
for pid in "${pids[@]}"; do wait "$pid"; done
for s in "${shapes[@]}"; do
 cat "out-$s-"* >"witnesses-$s.txt"
done
python3 "$d/reconcile.py" >summary.txt
python3 "$d/audit_samples.py" >audit-chambers.txt
python3 "$d/audit_samples.py" witnesses >audit-witnesses.txt
sha256sum -c "$d/replay.sha256"
cat audit-shapes.txt frontier-audit.txt audit-cut.txt summary.txt audit-chambers.txt audit-witnesses.txt
