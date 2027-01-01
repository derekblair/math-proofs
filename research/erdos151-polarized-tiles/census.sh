#!/bin/bash
set -eo pipefail
g++ -O3 -std=c++17 score.cpp -o score
"${1:-nauty-geng}" -q -t 11 | ./score 11 12
"${1:-nauty-geng}" -q -t 12 | ./score 12 12
