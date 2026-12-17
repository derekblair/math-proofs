#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c SHA256SUMS
cp profile10-pilot.js flat-margin-generator.js flat-terminal.cc "$d/"
(
cd "$d"
node profile10-pilot.js > ATLAS.log
node --max-old-space-size=1700 flat-margin-generator.js > MARGINS.log
printf '%s\n' '49768c11dbb57c06511dac32b24dc1842dcc3ce877c4cf8ab913300596539401  profiles10.json' '83b121fd12b2f245e01c1222dec76be44e533f31c419bfbed1a6a560a2d249f2  PROFILES.bin' '8bd2f725b20cc6b7edd94857538c3e7fd6b8d164669cb7f887a48f6174c1de4c  CANDIDATES.bin' | sha256sum -c -
g++ -std=c++20 -O3 flat-terminal.cc -o terminal
./terminal > TERMINAL.log
test ! -s SURVIVORS.txt
)
cmp "$d/ATLAS.log" ATLAS-COLD.log
cmp "$d/MARGINS.log" MARGINS.log
cmp "$d/TERMINAL.log" TERMINAL.log
cat TERMINAL.log
