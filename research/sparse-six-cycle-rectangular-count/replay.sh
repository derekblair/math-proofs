#!/bin/sh
set -eu
g++ -std=c++17 -O2 -DCYCLE_LENGTH=4 certify.cpp -o check4
g++ -std=c++17 -O2 certify.cpp -o check6
./check4 6144
./check6 6578
python3 verify_boxes.py
python3 verify.py
python3 layer_control.py
