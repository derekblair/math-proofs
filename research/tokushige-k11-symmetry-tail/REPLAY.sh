#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
g++ -std=c++20 -O3 -Wall -Wextra reference.cpp -o reference
g++ -std=c++20 -O3 -Wall -Wextra symmetry.cpp -o symmetry
python3 compare.py | awk '{if($1=="passed") print; else print $1,$2,$3}' | diff -u EXACT-COMPARISON.log -
