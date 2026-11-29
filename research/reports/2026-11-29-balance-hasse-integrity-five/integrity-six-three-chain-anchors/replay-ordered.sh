#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 gen3.py
python3 lpgen.py
python3 pair3.py 3
for target in fibre multipair vg-multi exact-ordered ordered-audit ordered-vg-audit majority-audit capmix weighted-mix; do
  g++ -O3 -std=c++17 "$target.cpp" -o "$target"
done
./fibre 4
./multipair 13 >mp.log
python3 multi-input.py
./capmix 5 300000000 > cap-terminal.log
./weighted-mix 5 250000 > weighted-terminal.log
./vg-multi 5 300000000 > vg-multi.log
python3 large-audit.py 27 > large-audit.log
python3 ordered-audit.py
python3 ordered-vg-audit.py
python3 majority-audit.py
# Adjustable timeout. Any interrupted run must be resumed only after its
# last complete checkpoint, not credited as terminal.
timeout "${1:-8m}" ./exact-ordered 5 300000000 15 26 >exact-terminal.log 2>exact-progress.log
cat exact-terminal.log
grep -F 'exact rows 16530588 hits 16530588 miss 0' exact-terminal.log
grep -F 'branch 5 calls 230675201 capped 0' exact-terminal.log
