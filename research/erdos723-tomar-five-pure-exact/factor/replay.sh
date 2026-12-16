#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node export_exterior.js exterior > EXTERIOR.log
python3 -I chart_compare.py exterior charts
c++ -O3 -std=c++20 factor_search.cpp -o factor_search
c++ -O3 -std=c++20 gate_fixture.cpp -o gate_fixture
c++ -O3 -std=c++20 full_gate.cpp -o full_gate
python3 -I gate_fixture.py | ./gate_fixture
if [ "$#" = 0 ]; then set -- 00 01 02 03 04 05 06 07 08 09 10 11 12 13 14 15; fi
sh run.sh "$@"
python3 -I check_survivors.py "$@"
python3 -I summarize.py . "$@"
