#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -O3 -std=c++17 -Wall -Wextra -Werror search.cpp -o "$work/check"
"$work/check" 15 | diff -u EXPECTED.txt -
cat EXPECTED.txt
