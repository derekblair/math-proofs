#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
ulimit -s 65536
cd "$tmp"
for d in 2 3 4; do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror -DTORSION="$d" "$src/torsion-lamp-cert.cpp" -o "long-$d"
  "./long-$d" 0 >"log-$d" 2>"torsion-$d-0.cert"
  grep -q '^covered ' "log-$d"
done
./long-2 -1 >log-neg 2>torsion-2-neg.cert
grep -q '^covered ' log-neg
c++ -std=c++17 -O3 -Wall -Wextra -Werror "$src/finite-torsion-cert.cpp" -o finite
mkdir finite-torsion
for spec in '2 0 3' '3 0 5' '4 0 7' '2 -1 8'; do
  read -r d k span <<<"$spec"
  for ((n=1;n<=span;++n)); do
    for ((c=0;c<d;++c)); do
      ./finite "$d" "$k" "$n" "$c" >"case-$d-$k-$n-$c" 2>"finite-torsion/$d.$k.$n.$c.cert"
    done
  done
done
sha256sum -c "$src/NONPRIMITIVE.sha256"
python3 "$src/verify_torsion.py"
python3 "$src/verify_finite_torsion.py"
