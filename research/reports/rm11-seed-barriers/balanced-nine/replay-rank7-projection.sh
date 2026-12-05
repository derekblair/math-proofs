#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
cxx=${CXX:-c++}; read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank7-weight104-clean rank7-weight104-four-size21 rank7-weight104-projection20 rank7-weight107-four-size21 rank7-q19-disjoint rank7-weight104-q19; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$here/$p.cpp" -o "$p"
done
for p in rank7-weight104-clean rank7-weight104-four-size21 rank7-weight104-projection20 rank7-weight107-four-size21; do
 "./$p" | diff - "$here/$p.log"
done
for w in 104 107; do ./rank7-q19-disjoint "$w" | diff - "$here/rank7-q19-$w.log"; done
for i in 1 2 3; do ./rank7-weight104-q19 "$i"; done | diff - "$here/rank7-weight104-q19.log"
