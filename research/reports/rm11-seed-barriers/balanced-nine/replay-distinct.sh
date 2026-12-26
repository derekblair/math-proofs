#!/usr/bin/env bash
set -euo pipefail
s=${1:?Pass short support hex}; n=${2:?Pass negative mask hex}
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cxx=${CXX:-c++}
read -r -a extra <<< "${EXTRA_CXXFLAGS:-}"
for p in first-odd-orbits distinct-trie-roster distinct-even-gray; do
 "$cxx" -O3 "${extra[@]}" -std=c++20 -Wall -Wextra -Werror "$p.cpp" -o "$t/$p"
done
PRINT_ORBITS=1 "$t/first-odd-orbits" "$s" "$n" |
 awk 'NF==3&&$1~/^[0-9a-f]+$/&&length($1)==8' > "$t/first"
while read -r a b ignored; do
 DUMP=1 "$t/distinct-trie-roster" "$s" "$n" "$a" "$b"
done <"$t/first" >"$t/roster"
printf "FIRST_CASES %s\n" "$(grep -c '^A ' "$t/roster")"
printf "ROSTER_SHA256 %s\n" "$(shasum -a256 "$t/roster" | cut -d' ' -f1)"
awk '$1=="candidate"{print $2,$3,$4,$5,$6,$7}' "$t/roster" |
 "$t/distinct-even-gray" "$s" "$n" 2>"$t/even-progress"
