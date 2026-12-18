#!/bin/sh
set -eu
for k in 4 6 8; do
    g++ -O3 -std=c++17 -DCYCLE_LENGTH=$k certify_cycle.cpp -o check_cycle
    case $k in
      4) ./check_cycle 5900;;
      6) ./check_cycle 6578;;
      8) ./check_cycle 7040;;
    esac
done
python3 book3.py
python3 book4.py
g++ -O3 -std=c++17 certify_theta.cpp -o check_theta
./check_theta 2 119040
./check_theta 3 119040
python3 certify_missing.py 119040
python3 bip.py
python3 verify_bip.py
