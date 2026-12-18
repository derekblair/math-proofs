#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
g++ -O3 -std=c++20 "$src/rank7-generic-projection-certify-cuts.cpp" -o certcuts
python3 "$src/generate-rank7-row26-cuts.py" > RankSevenRow26PhysicalCuts.lean
cmp RankSevenRow26PhysicalCuts.lean "$src/RankSevenRow26PhysicalCuts.lean"
lean --trust=0 -DwarningAsError=true --stdin < RankSevenRow26PhysicalCuts.lean
