#!/usr/bin/env bash
set -euo pipefail
r="$(cd "$(dirname "$0")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp "$r"/*.py "$r"/*.cpp "$w"
cd "$w"
python3 quintic-shared-five-full-dead-export.py
python3 quintic-shared-three-full-dead-export.py
g++ -O3 -std=c++17 quintic-shared-full-sector.cpp -o quintic-shared-full-sector
g++ -O3 -std=c++17 quintic-transfer-dump.cpp -o quintic-transfer-dump
./quintic-shared-full-sector 10 < quintic-shared-five-dead.txt | tee five.out
grep -Fx '10 dead 0 bounded 0 unbounded 0 primitive 4572' five.out
./quintic-shared-full-sector 8 < quintic-shared-three-dead.txt | tee three.out
grep -Fx '8 dead 120 bounded 0 unbounded 0 primitive 120' three.out
python3 quintic-transfer-independent-replay.py
