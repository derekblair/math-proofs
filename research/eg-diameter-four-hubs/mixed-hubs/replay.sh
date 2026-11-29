#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
sm=SHA256SUMS
sha256sum -c "$sm"
${CXX:-g++} -O3 -std=c++17 n45.cpp -o "$work/n45"
"$work/n45" > "$work/RUN.log"
cmp RUN.log "$work/RUN.log"
tail -n 1 "$work/RUN.log"
