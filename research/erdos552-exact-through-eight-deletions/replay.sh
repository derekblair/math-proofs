#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
bin="$(mktemp)"
trap 'rm -f "$bin"' EXIT
g++ -std=c++20 -O3 -Wall -Wextra scan.cpp -o "$bin"
"$bin" | diff -u REPLAY.log -
python3 factor.py | diff -u FACTOR.log -
