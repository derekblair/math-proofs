#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
run=$(mktemp -d)
trap 'rm -rf "$run"' EXIT
${CXX:-c++} -O3 -std=c++17 -Wall -Wextra order23.cpp -o "$run/check"
"$run/check" 23 23 | diff -u EXPECTED23.txt -
