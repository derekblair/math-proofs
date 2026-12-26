#!/bin/sh
set -eu
atlas=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c ALL-L-SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$atlas" "$d/profiles10.json"
cp length29-all-L-pairlist.js length29-all-L-pair-terminal.cc "$d/"
(
cd "$d"
printf '%s\n' '49768c11dbb57c06511dac32b24dc1842dcc3ce877c4cf8ab913300596539401  profiles10.json' | sha256sum -c -
node --max-old-space-size=1700 length29-all-L-pairlist.js > ALL-L-PAIRGEN.log
printf '%s\n' 'b901107338cefddd49caab434c14ab24436911845f2f4600a86536a7b1e49d08  ALL-L-PAIRS.bin' | sha256sum -c -
g++ -std=c++20 -O3 length29-all-L-pair-terminal.cc -o terminal
./terminal > ALL-L-PAIR-TERMINAL.log
test ! -s ALL-L-PAIR-SURVIVORS.txt
)
cmp "$d/ALL-L-PAIRGEN.log" ALL-L-PAIRGEN.log
cmp "$d/ALL-L-PAIR-TERMINAL.log" ALL-L-PAIR-TERMINAL.log
cat ALL-L-PAIR-TERMINAL.log
