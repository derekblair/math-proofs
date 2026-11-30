#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
ref="$d/../integrity-six-five-antichain-mid"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
lake env lean --version
for f in SwapRanks MajorityCuts; do
  lake env lean --root="$d" -o "$build/$f.olean" "$d/$f.lean"
done
cd "$build"
g++ -O3 -std=c++17 "$d/terminal.cpp" -o terminal
g++ -O3 -std=c++17 "$ref/fast.cpp" -lgmpxx -lgmp -o fast
g++ -O3 -std=c++17 "$ref/exact.cpp" -lgmpxx -lgmp -o exact
counts=(4002 20005 65286 150342 229048 290226 555650 2079088 13507737)
for ((k=0;k<=8;++k)); do
  if ((k<=5)); then
    ./terminal "$k" 18446744073709551615 2>"generator-$k.txt" | tee "rows-$k.txt" |
      ./fast >"unresolved-$k.txt" 2>"anchor-$k.txt"
    ./exact <"rows-$k.txt" >"unresolved-gmp-$k.txt" 2>"gmp-$k.txt"
    test ! -s "unresolved-gmp-$k.txt"
    grep -F "rows ${counts[k]} balanced-anchor ${counts[k]} unresolved 0 " "gmp-$k.txt"
  else
    ./terminal "$k" 18446744073709551615 2>"generator-$k.txt" |
      ./fast >"unresolved-$k.txt" 2>"anchor-$k.txt"
  fi
  test ! -s "unresolved-$k.txt"
  grep -F "rows ${counts[k]} byOpp " "generator-$k.txt"
  grep -F "rows ${counts[k]} balanced-anchor ${counts[k]} unresolved 0 " "anchor-$k.txt"
done
