#!/bin/sh
set -eu
python3 replay.py
build=$(mktemp)
trap 'rm -f "$build"' EXIT HUP INT TERM
"${CXX:-c++}" -O3 -std=c++17 literal.cpp -o "$build"
"$build"
