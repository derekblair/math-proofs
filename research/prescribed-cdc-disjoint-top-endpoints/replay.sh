#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]; C=$(cd -- "$1" && pwd)
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
for f in proper-producer proper-audit disjoint cross192; do "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"; done
"${LEAN:-lean}" "$D/Cap404.lean"
./proper-producer 5 15000000 2000 >proper.log
printf '%s\n' '03c85662313d3a374b255c8f5798d4a9fe9652bf74453b2f4ccb92f4c7ee30e5  BASIS.out' 'eb49e1481399aeb28fef6c2510b847fed279de9d8358e78d1463a42ca224d756  WITNESSES.txt' | sha256sum -c -
./proper-audit BASIS.out WITNESSES.txt
./disjoint BASIS.out WITNESSES.txt 90000000 | tee disjoint.log
grep -F 'COMPLETE disjoint-top terminal 42227100 exact, 0 pure exceptions' disjoint.log
python3 "$D/literal.py" DISJOINT.out DISJOINT-trees.txt
cp "$C/MINIMUM.out" .
printf '%s\n' 'ecb30837368e32e23d0b00e3bdf13f37656377d125ec1dc536538858e29da66a  MINIMUM.out' | sha256sum -c -
./cross192 DISJOINT.out MINIMUM.out 240000000 >cross.log
grep -F 'COMPLETE mixed endpoint 192/disjoint 897 by 238500 exact 213934500 min 592 pure 0' cross.log
echo 'DISJOINT AND ASYMMETRIC TWO-BRANCH GATES CHECKED'
