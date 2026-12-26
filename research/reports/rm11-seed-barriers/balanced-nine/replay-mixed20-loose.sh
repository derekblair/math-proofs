#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
cxx=${CXX:-c++}; read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank5-eleven-low rank5-eleven-low-orbits rank6-expanded-ten rank6-expanded-ten-orbits rank6-mixed20-loose; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$here/$p.cpp" -o "$p"
done
./rank5-eleven-low >rank5-eleven-low.out
./rank5-eleven-low-orbits | tee rank5-eleven-low-orbits.log | diff - "$here/rank5-eleven-low-orbits.log"
./rank6-expanded-ten >rank6-expanded-ten.out
./rank6-expanded-ten-orbits | tee rank6-expanded-ten-orbits.log | diff - "$here/rank6-expanded-ten-orbits.log"
sed 's/score+=a\[dom\[i\]\^d\]\*a\[dom\[i\]\^d\]/score+=a[dom[i]^d]*a[dom[i]^d]*a[dom[i]^d]/;s/score>score0/score>=score0/' "$here/rank6-mixed20-loose.cpp" >alt.cpp
"$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror alt.cpp -o alt
for b in 31 34; do (
 ./rank6-mixed20-loose "$b" 0 >"$b.log"
 diff "$b.log" "$here/mixed20-loose-$b.log"
 ./alt "$b" 0 >"$b.alt"
 cmp <(sed 's/ slots [0-9]*//' "$b.alt"|tail -1) <(sed 's/ slots [0-9]*//' "$b.log"|tail -1)
 cat "$b.alt"
) &
 eval "p$b=$!"
done
wait "$p31"; wait "$p34"
