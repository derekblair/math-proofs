#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export PYTHONOPTIMIZE=0
cp seed022.TD td_three_cert.cpp gen_nets.py independent_seed_chart.py validate_charts.py add_split_control.py gen_seed_certificate.py "$W/"
cd "$W"
python3 gen_nets.py
"${CXX:-g++}" -std=c++20 -O3 td_three_cert.cpp -o td_three_cert
./td_three_cert seed022.TD > TD3-SEED022-CERT.log
test "$(grep -c '^case ' TD3-SEED022-CERT.log)" = 84
test "$(grep -c '^CHART ' TD3-SEED022-CERT.log)" = 73
! grep -qE 'capped 1|POTENTIAL THREE' TD3-SEED022-CERT.log
python3 independent_seed_chart.py seed022.TD TD3-SEED022-CERT.log
python3 validate_charts.py seed022.TD TD3-SEED022-CERT.log
python3 add_split_control.py seed022.TD TD3-SEED022-CERT.log
python3 gen_seed_certificate.py > SeedTripled.lean
cmp SeedTripled.lean "$R/SeedTripled.lean"
"${LEAN:-lean}" -j1 -s65536 SeedTripled.lean
