#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=0
sha256sum -c --quiet SHA256SUMS
${CXX:-g++} -O3 -std=c++20 orbit_perms.cpp -o orbit-perms
./orbit-perms f3 2>&1 | diff -u F3-ORBITS.log -
./orbit-perms cyclic 2>&1 | diff -u CYCLIC-ORBITS.log -
python3 orbit_rep_only.py | diff -u ORBIT-REP.log -
${CXX:-g++} -O3 -std=c++20 orbit_packet_outer.cpp -o orbit-packet-outer
./orbit-packet-outer > ORBIT-PACKET-OUTER.NEW.log
diff -u ORBIT-PACKET-OUTER.log ORBIT-PACKET-OUTER.NEW.log
python3 projection_verify.py | diff -u ORBIT-PROJECTION-CONTROL.log -
python3 generate_orbit_tiles.py
sha256sum -c --quiet SHA256SUMS
./lean.sh -o OrbitTileData.olean OrbitTileData.lean
./lean.sh -o OrbitTileLean.olean OrbitTileLean.lean | diff -u ORBIT-TILES-LEAN.log -
