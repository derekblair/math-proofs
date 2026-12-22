#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Contact.lean
python3 Literal-Control.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 independent.cpp -o "$work/check"
"$work/check" COMB.out BASIS.out
if [ "${REGENERATE:-0}" = 1 ]; then
  g++ -O3 -std=c++20 tagged-comb.cpp -o "$work/producer"
  (cd "$work"; ./producer "$here/BASIS.out" "$here/WITNESSES.txt" 10000000)
  cmp "$work/COMB.out" COMB.out
fi
