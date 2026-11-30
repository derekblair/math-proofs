#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
lake env lean --version
lake env lean --root="$d" -o "$temp/MiddleSignature.olean" "$d/MiddleSignature.lean"
cd "$temp"
g++ -std=c++17 -O3 "$d/generator.cpp" -o generator
g++ -std=c++17 -O3 "$d/evaluate.cpp" -lgmpxx -lgmp -o evaluate
: >counts.txt
: >exact-all.txt
for m in 0 1; do
 for k in $(seq 0 8); do
  ./generator "$k" "$m" emit 2>>counts.txt | tee "fixture-$m-$k.txt" |
   ./evaluate >"unresolved-$m-$k.txt" 2>"eval-$m-$k.txt"
  printf '%s %s --- %s --- bytes %s\n' "$m" "$k" "$(cat "eval-$m-$k.txt")" "$(wc -c < "unresolved-$m-$k.txt")" >>exact-all.txt
 done
done
cmp "$d/counts.txt" counts.txt
cmp "$d/exact-all.txt" exact-all.txt
python3 "$d/audit.py" >audit.txt
python3 "$d/audit.py" unresolved >resolutions.txt
cmp "$d/audit.txt" audit.txt
cmp "$d/resolutions.txt" resolutions.txt
cat exact-all.txt audit.txt resolutions.txt
