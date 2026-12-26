#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cd "$t"
cxx=${CXX:-c++}
read -r -a flags <<< "${EXTRA_CXXFLAGS:-}"
for p in rank6-low-catalog rank6-low-affine-orbits rank6-weight31-symmetry; do
 "$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror "$here/$p.cpp" -o "$p"
done
./rank6-low-catalog >rank6-low-catalog.out
./rank6-low-affine-orbits | tee rank6-low-affine-orbits.log | diff - "$here/rank6-low-affine-orbits.log"
# Reassign the hard domain frequencies first using a cubic score and reversed tie order.
sed 's/score+=a\[dom\[i\]\^d\]\*a\[dom\[i\]\^d\]/score+=a[dom[i]^d]*a[dom[i]^d]*a[dom[i]^d]/;s/score>score0/score>=score0/' "$here/rank6-weight31-symmetry.cpp" > alternate.cpp
"$cxx" -O3 "${flags[@]}" -std=c++20 -Wall -Wextra -Werror alternate.cpp -o alternate
for i in 1 2; do
 (
  ./rank6-weight31-symmetry "$i" >"$i.log"
  diff "$i.log" "$here/rank6-weight31-symmetry-$i.log"
  ./alternate "$i" >"$i.alt"
  cmp <(sed 's/ slots [0-9]*//' "$i.alt" | tail -1) <(sed 's/ slots [0-9]*//' "$i.log" | tail -1)
  cat "$i.alt"
 ) &
 eval "p$i=$!"
done
wait "$p1"
wait "$p2"
