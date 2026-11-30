#!/usr/bin/env bash
set -euo pipefail
s="$1"
while read -r m; do
 for flip in 0 1; do
  for k in {0..8}; do ./generator "$s" "$k" "$m" "$flip" emit; done
 done
done < "$s-orbit-masks.txt" 2>"gen-$s.txt" |
 ./evaluate "$s" >"unresolved-$s.txt" 2>"eval-$s.txt"
