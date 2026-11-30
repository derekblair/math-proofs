#!/usr/bin/env bash
set -euo pipefail
D=$(cd -- "$(dirname -- "$0")" && pwd); cd "$D"; sha256sum -c SOURCE.sha256
mode=all
if [[ $# != 0 ]]; then [[ $# == 2 && "$1" == --cache ]]; cache=$(cd -- "$2" && pwd);mode=cache;fi
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT; cd "$tmp"
build() { for f in "$@"; do "${CXX:-g++}" -O3 -std=c++20 "$D/$f.cpp" -o "$f"; done; }
"${LEAN:-lean}" "$D/Cap320.lean"
if [[ $mode == all ]]; then
 build proper-producer proper-audit colour4 narrow128
 ./proper-producer 5 15000000 2000 >proper.log
 printf '%s\n' '03c85662313d3a374b255c8f5798d4a9fe9652bf74453b2f4ccb92f4c7ee30e5  BASIS.out' 'eb49e1481399aeb28fef6c2510b847fed279de9d8358e78d1463a42ca224d756  WITNESSES.txt' | sha256sum -c -
 ./proper-audit BASIS.out WITNESSES.txt
 ./colour4 states.txt labelled.txt trans.txt recipes.txt
 python3 "$D/Prep192.py" states.txt BASIS.out > proper.txt
 ./narrow128 proper.txt 192 250000000 30000 >worklist.log
 grep -F 'COMPLETE exact 152203867 scalar 779071266 orbit 931275133 states 7061 wide 152111009 periodic 26149' worklist.log
else
 cp "$cache/NARROW.out" .
fi
printf '%s\n' 'e36376db06f5593644d516f4d64594204f039711870728b746dd29609002e677  NARROW.out' | sha256sum -c -
build compress verify-cover narrow-majority
./compress NARROW.out 5000 1200000 192
printf '%s\n' 'ecb30837368e32e23d0b00e3bdf13f37656377d125ec1dc536538858e29da66a  MINIMUM.out' '9f443fd7605f63877137e57b26761af235de43a50612abf69bd1af0610430acf  MINIMUM-COVER.out' | sha256sum -c -
./verify-cover NARROW.out MINIMUM.out MINIMUM-COVER.out
./narrow-majority MINIMUM.out 400000000 >terminal.log
grep -F 'COMPLETE conditioned192 endpoint 897 basis orbits 213929820 exact products; min 572, pure exceptions 0' terminal.log
echo 'CONDITIONED WIDTH192 ENDPOINT MAJORITY CHECKS COMPLETE'
