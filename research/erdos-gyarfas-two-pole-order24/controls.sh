#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -O3 -std=c++20 -Wall -Wextra -Werror shard.cpp -o "$tmp/shard"
c++ -O3 -std=c++17 order23-reference.cpp -o "$tmp/reference"
"$tmp/reference" 19 6 > "$tmp/reference.log"
for n in $(seq 6 19); do
  "$tmp/shard" init "$n" "$tmp/n$n" 64
  "$tmp/shard" audit "$n" "$tmp/n$n"
  python3 driver.py "$tmp/n$n" --workers 2 --seconds .05 --budget 47 --bin "$tmp/shard"
  python3 driver.py "$tmp/n$n" --workers 3 --seconds 180 --budget 3000000 --bin "$tmp/shard"
  python3 snapshot.py "$tmp/n$n" --strict > "$tmp/result$n"
  got=$(sed -n 's/.* leaves=\([0-9]*\).*/\1/p' "$tmp/result$n")
  want=$(sed -n "s/^n=$n .*tested for c16=\([0-9]*\)$/\1/p" "$tmp/reference.log")
  test "$got" = "$want"
  echo "CONTROL order=$n exact_leaf_count=$got"
done
