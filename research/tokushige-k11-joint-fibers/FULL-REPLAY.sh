#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c FULL.sha256 >&2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
python3 known.py conditional-shapes.tsv SAFE-NEW.tsv > "$build/known"
g++ -std=c++20 -O3 -Wall -Wextra literal-full.cpp -o "$build/literal"
"$build/literal" < "$build/known" | diff -u NEW.log -
