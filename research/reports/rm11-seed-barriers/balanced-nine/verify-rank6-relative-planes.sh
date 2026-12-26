#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-c++}
read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank6-relative-plane-orbits relative-plane-dump relative-plane-lift rank6-low-catalog rank6-signatures; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$root/$p.cpp" -o "$p"
done
cp "$root/rank6-low-affine-orbits.log" "$root/run-relative-planes.sh" .
./rank6-low-catalog >rank6-low-catalog.out
./rank6-signatures >rank6-signatures-cpp.tsv
diff - rank6-signatures-cpp.tsv <"$root/rank6-relative-signatures.tsv"
./rank6-relative-plane-orbits | tee rank6-relative-plane-orbits.log | diff - "$root/rank6-relative-plane-orbits.log"
mkdir relative-planes
bash run-relative-planes.sh
for f in relative-planes/*.out; do printf '%s ' "${f#relative-planes/}"; head -1 "$f"; done |
 diff - "$root/relative-plane-terminal.log"
