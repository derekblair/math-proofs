#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
p=../tokushige-k11-joint-fibers
q=../tokushige-k11-balanced-coarsening
{ node group2.js; node group3.js; } | diff -u SEEDS.log -
{
 python3 "$p/known.py" "$p/conditional-shapes.tsv" "$p/SAFE-NEW.tsv"
 sed 's/,/ /g; s/^/tail 0 /' "$q/CLOSURE.tsv"
 awk -F '\t' '{gsub(/,/," ",$1);print "left "$2" "$1}' "$q/REMAINING.tsv"
} > "$build/input"
g++ -std=c++20 -O3 -Wall -Wextra scope_group23.cpp -o "$build/census"
"$build/census" < "$build/input" | diff -u GROUP23-SCOPE.log -
