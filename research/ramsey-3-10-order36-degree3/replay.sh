#!/bin/sh
set -eu
catalog=${1:-r39-32-e104.g6}
catalog=$(realpath "$catalog")
actual=$(sha256sum "$catalog")
[ "${actual%% *}" = feb5bd789012d9657246d235d3181db3bf607933085bf462ce05cd9703d15eef ] || { echo "Unexpected external catalog bytes" >&2; exit 1; }
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for basename in glue36 gluefold; do
 c++ -std=c++20 -O3 "$basename.cpp" -o "$work/$basename"
 "$work/$basename" < "$catalog" > "$work/$basename.log"
 cat "$work/$basename.log"
 cmp "$basename.log" "$work/$basename.log"
done
