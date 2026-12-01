#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
c++ -O3 -Wall -Wextra -std=c++17 check.cpp -o "$tmp/check"
"$tmp/check"
