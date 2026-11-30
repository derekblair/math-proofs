#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
lake env lean --version
lake env lean --root="$d" -o "$t/MiddleSwap.olean" "$d/MiddleSwap.lean"
cd "$t"
g++ -std=c++17 -O3 "$d/generator.cpp" -o generator
g++ -std=c++17 -O3 "$d/evaluate.cpp" -lgmpxx -lgmp -o evaluate
g++ -std=c++17 -O3 "$d/literal.cpp" -o literal
for shape in double fork; do
 for m in {0..7}; do
  [[ "$shape" == double && "$m" -ge 4 ]] && continue
  for r in 0 1; do
   for k in {0..8}; do
    ./generator "$shape" "$k" "$m" "$r" emit 2>>counts.txt |
     ./evaluate "$shape" >"unresolved-$shape-$m-$r-$k.txt" 2>>exact.txt
   done
  done
 done
done
python3 "$d/audit.py" > audit.txt
for shape in double fork; do
 cat unresolved-"$shape"-*.txt | ./literal "$shape" > "compiled-$shape.txt"
done
sha256sum -c "$d/replay.sha256"
cat "$d/summary.txt"
