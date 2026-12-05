#!/bin/sh
set -eu
atlas=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c LIGHT-TWINS-SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$atlas" "$d/profiles10.json"
cp length29-light-twins-extra.js length29-light-twins-extra-terminal.cc "$d/"
(
cd "$d"
printf '%s\n' '49768c11dbb57c06511dac32b24dc1842dcc3ce877c4cf8ab913300596539401  profiles10.json' | sha256sum -c -
node --max-old-space-size=1700 length29-light-twins-extra.js > LIGHT-TWINS-EXTRA-GEN.log
printf '%s\n' '3be848ebf2e15dcb9501148bf2fe500a844242d66df704d66b8bc694d46c05be  LIGHT-TWINS-EXTRA.bin' | sha256sum -c -
g++ -std=c++20 -O3 length29-light-twins-extra-terminal.cc -o terminal
./terminal > LIGHT-TWINS-EXTRA-TERMINAL.log
test ! -s LIGHT-TWINS-EXTRA-SURVIVORS.txt
)
cmp "$d/LIGHT-TWINS-EXTRA-GEN.log" LIGHT-TWINS-EXTRA-GEN.log
cmp "$d/LIGHT-TWINS-EXTRA-TERMINAL.log" LIGHT-TWINS-EXTRA-TERMINAL.log
cat LIGHT-TWINS-EXTRA-TERMINAL.log
