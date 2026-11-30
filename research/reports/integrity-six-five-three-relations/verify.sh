#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
r="$(mktemp -d)"
trap 'rm -rf "$r"' EXIT
lake env lean --version
lake env lean --root="$d" -o "$r/TwoSidedAnchors.olean" "$d/TwoSidedAnchors.lean"
cd "$r"
cp "$d"/*-orbit-masks.txt .
g++ -std=c++17 -O3 "$d/generator.cpp" -o generator
g++ -std=c++17 -O3 "$d/evaluate.cpp" -lgmpxx -lgmp -o evaluate
g++ -std=c++17 -O3 "$d/literal.cpp" -o literal
python3 "$d/audit_frontier.py" >frontier-audit.txt
pids=()
for s in star chain fence forkedge; do
 bash "$d/run.sh" "$s" &
 pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
pids=()
for s in star chain forkedge; do
 ./literal "$s" <"unresolved-$s.txt" >"witnesses-$s.txt" &
 pids+=("$!")
done
split -d -a 2 -l 150000 unresolved-fence.txt literal-in-
for p in literal-in-*; do
 ./literal fence <"$p" >"literal-out-${p##*-}" &
 pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
cat literal-out-* >witnesses-fence.txt
python3 "$d/reconcile.py" >summary.txt
python3 "$d/audit_samples.py" >audit-chambers.txt
python3 "$d/audit_samples.py" witnesses >audit-witnesses.txt
sha256sum -c "$d/replay.sha256"
cat summary.txt audit-chambers.txt audit-witnesses.txt
