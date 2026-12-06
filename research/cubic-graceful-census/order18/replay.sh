#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
sha256sum -c SHA256SUMS
cd "$work"
"${GENG:-geng}" -cd3D3 18 27 >cubic18.g6
"${CXX:-g++}" -O3 -std=c++20 "$here/distinct.cpp" -o distinct
./distinct <cubic18.g6
"${CXX:-g++}" -O3 -std=c++20 "$here/search.cpp" -o search
./search 1000000 <cubic18.g6 >labels18.txt
sha256sum -c "$here/DATA-SHA256SUMS"
python3 "$here/verify.py" cubic18.g6 labels18.txt 41301
