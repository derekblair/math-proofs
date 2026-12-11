#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-g++}
"$cxx" -std=c++20 -O3 -Wall -Wextra check-seed-pair.cpp -o "$tmp/check"
"$cxx" -std=c++20 -O3 -Wall -Wextra -DRECHECK_NO_ARC check-seed-pair.cpp -o "$tmp/audit"
pairs=("0 0" "0 1" "0 2" "3 0" "4 0" "2 1" "3 1" "4 1" "2 2" "3 2" "4 2" "3 3" "4 3" "4 4")
for pair in "${pairs[@]}"; do
    read -r a b <<<"$pair"
    "$tmp/check" "$a" "$b" seeds.txt
done
for pair in "0 2" "2 2"; do
    read -r a b <<<"$pair"
    "$tmp/audit" "$a" "$b" seeds.txt
done
