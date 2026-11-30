#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Control.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
"${CXX:-c++}" -O3 -std=c++20 audit.cpp -o "$tmp/audit"
"$tmp/audit" FIXTURE.txt
python3 literal.py
