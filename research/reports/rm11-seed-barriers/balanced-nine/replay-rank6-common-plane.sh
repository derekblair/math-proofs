#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
cxx=${CXX:-c++}
read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank6-low-catalog rank6-low-affine-orbits rank6-signatures common-plane-dump rank6-common-plane-lift; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$root/$p.cpp" -o "$p"
done
./rank6-low-catalog >rank6-low-catalog.out
python3 "$root/rank6-weight28-fibres.py"
./rank6-low-affine-orbits | tee rank6-low-affine-orbits.log | diff - "$root/rank6-low-affine-orbits.log"
./rank6-signatures >rank6-signatures-cpp.tsv
DUMP=1 ./common-plane-dump >common-plane-candidates.out
tail -1 common-plane-candidates.out
./rank6-common-plane-lift | tee lift.log
diff - "$root/rank6-common-plane-lift.log" <lift.log
