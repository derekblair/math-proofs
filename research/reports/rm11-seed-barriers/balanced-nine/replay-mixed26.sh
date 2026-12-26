#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
cxx=${CXX:-c++}; read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank5-eleven-low rank5-eleven-low-orbits rank6-mixed-weight26; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$here/$p.cpp" -o "$p"
done
./rank5-eleven-low >rank5-eleven-low.out
./rank5-eleven-low-orbits | tee rank5-eleven-low-orbits.log | diff - "$here/rank5-eleven-low-orbits.log"
cp "$here/rank6-low-affine-orbits.log" .
sed 's/score+=a\[dom\[i\]\^d\]\*a\[dom\[i\]\^d\]/score+=a[dom[i]^d]*a[dom[i]^d]*a[dom[i]^d]/;s/score>score0/score>=score0/' "$here/rank6-mixed-weight26.cpp" >alt.cpp
"$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror alt.cpp -o alt
for i in 1 2; do
 ./rank6-mixed-weight26 "$i" | tee "$i.log" | diff - "$here/rank6-mixed26-$i.log"
 ./alt "$i" >"$i.alt"
 cmp <(sed 's/ slots [0-9]*//' "$i.alt"|tail -1) <(sed 's/ slots [0-9]*//' "$i.log"|tail -1)
done
