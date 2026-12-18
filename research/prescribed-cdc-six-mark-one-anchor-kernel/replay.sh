#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 producer.py 4 1 | diff -u CENSUS.log -
"${CXX:-g++}" -std=c++20 -O2 -o "$tmp/check" independent.cpp
"$tmp/check" 4 1 | diff -u CENSUS.log -
"${LEAN:-lean}" Anchor.lean | diff -u LEAN.log -
