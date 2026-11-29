#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
c++ -O3 -std=c++17 -Wall -Wextra -Werror dipole-cosets-normal-part.cpp -o "$tmp/coset"
c++ -O3 -std=c++17 -Wall -Wextra -Werror dipole-affine-action.cpp -o "$tmp/affine"
python3 verify_nonregular.py cosets-cert.txt affine-action-cert.txt
"$tmp/coset" 2 >"$tmp/coset.log" 2>"$tmp/coset.txt"
"$tmp/affine" 2 >"$tmp/affine.log" 2>"$tmp/affine.txt"
! grep -q 'not covered' "$tmp/coset.log" "$tmp/affine.log"
cmp cosets-cert.txt "$tmp/coset.txt"
cmp affine-action-cert.txt "$tmp/affine.txt"
python3 verify_nonregular.py "$tmp/coset.txt" "$tmp/affine.txt"
