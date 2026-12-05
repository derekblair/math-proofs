#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp dipole-cert.cpp dipole-jordan3.cpp make-dipole-variants.py "$tmp/"
cd "$tmp"
python3 make-dipole-variants.py
for srcname in dipole-cert dipole-jordan3 both-quadratic-cert triple-cert; do
  c++ -std=c++17 -O3 -Wall -Wextra -Werror "$srcname.cpp" -o "$srcname"
done
./dipole-cert 2 1009 >summary 2>certificate.txt
! grep -q 'not covered' summary
cmp "$src/certificate.txt" certificate.txt
python3 "$src/verify-dipole.py" certificate.txt
python3 "$src/sharp_dipole.py"
for p in 2 5 7; do
  run=both-quadratic-cert; mode=--field
  if ((p==7)); then run=triple-cert; mode=--three; fi
  "./$run" 2 "$p" >summary 2>cert
  ! grep -q 'not covered' summary
  python3 "$src/verify-dipole.py" "$mode" "$p" cert
done
./dipole-jordan3 2 >summary 2>cert
! grep -q 'not covered' summary
python3 "$src/verify-dipole-jordan3.py" cert
