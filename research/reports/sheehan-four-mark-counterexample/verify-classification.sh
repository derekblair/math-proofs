#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
g++ -std=c++20 -O3 "$d/marked-full-census.cpp" -o "$w/blocks"
g++ -std=c++20 -O3 "$d/literal-full11.cpp" -o "$w/literal"
"$w/blocks" 4 11 11 > "$w/all.txt"
"$w/literal" > "$w/literal.rows" 2>"$w/literal.log"
grep -Fx 'blue 157931 matchings 55 checks 8686205 singletons 176' "$w/literal.log"
awk '/^SINGLETON/{printf "11"; for(i=4;i<=7;i++) printf " %s",$i; for(i=9;i<=19;i++) printf " %s",$i; print ""}' "$w/all.txt" | sort > "$w/blocks.sorted"
sort "$w/literal.rows" > "$w/literal.sorted"
cmp "$w/blocks.sorted" "$w/literal.sorted"
printf '%s  %s\n' '6fba40cc6a6f7a548dbe69b80da3291355cfd2d51ed09c5f3136dbb62273108f' "$w/blocks.sorted" | sha256sum -c
python3 "$d/classify-11.py" "$w/all.txt" > "$w/classes.txt"
diff -u "$d/four-marked-classes.txt" "$w/classes.txt"
