#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
cxx=${CXX:-c++}; read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank5-eleven-low rank5-eleven-low-orbits rank6-expanded-ten rank6-expanded-ten-orbits rank6-mixed20-tight; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$here/$p.cpp" -o "$p"
done
./rank5-eleven-low >rank5-eleven-low.out
./rank5-eleven-low-orbits | tee rank5-eleven-low-orbits.log | diff - "$here/rank5-eleven-low-orbits.log"
./rank6-expanded-ten >rank6-expanded-ten.out
./rank6-expanded-ten-orbits | tee rank6-expanded-ten-orbits.log | diff - "$here/rank6-expanded-ten-orbits.log"
for row in '31 1' '34 1' '34 2' '34 3'; do
 read -r a t <<<"$row"
 ./rank6-mixed20-tight "$a" "$t" | diff - "$here/mixed20-tight-$a-$t.log"
done
