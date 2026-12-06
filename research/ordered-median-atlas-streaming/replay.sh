#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -O3 -std=c++20 -Wall -Wextra -pedantic atlas.cpp -o "$work/atlas"
for h in 4 5 6 7; do "$work/atlas" "$h" "$(((h-1)*(h-2)/2))" audit literal; done
for h in 8 9; do
  "$work/atlas" "$h" "$(((h-1)*(h-2)/2))" dense dump > "$work/new"
  node overlap-reference.js "$h" > "$work/old"
  cmp "$work/old" "$work/new"
  echo "h=$h exact ordered-word equality: $(wc -l < "$work/new") outputs"
done
out=$("$work/atlas" 45 1 narrow)
[[ "$out" == "h=45 b=1 count=947 hist=1,946," ]]
echo "$out"
