#!/bin/sh
set -eu
g++ -std=c++17 -O2 -DCYCLE_LENGTH=8 certify_cycle.cpp -o check8
./check8 7040
python3 verify_boxes.py
python3 certify_book.py
python3 quot8.py
python3 control.py
