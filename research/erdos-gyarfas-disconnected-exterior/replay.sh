#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 verify.py
python3 fixed_paths.py
c++ -O3 -std=c++17 -Wall -Wextra -Werror order20.cpp -o "$work/check"
"$work/check" 20 | diff -u EXPECTED20.txt -
cat EXPECTED20.txt
