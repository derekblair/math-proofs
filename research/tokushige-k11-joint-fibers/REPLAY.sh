#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
python3 known.py conditional-shapes.tsv SAFE-NEW.tsv > "$build/known"
g++ -std=c++20 -O3 -Wall -Wextra enumerate.cpp -o "$build/enumerate"
"$build/enumerate" < "$build/known" | diff -u NEW.log -
g++ -std=c++20 -O3 -Wall -Wextra literal.cpp -o "$build/literal"
cat "$build/known" SAMPLE.log | "$build/literal" | sed -n '1,40p' | diff -u EXPECTED-LITERAL.log -
