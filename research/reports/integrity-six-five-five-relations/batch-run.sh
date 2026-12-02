#!/usr/bin/env bash
set -euo pipefail
s="$1"
./cut-generator "$s" --batch <"$s-orbit-masks.txt" 2>"gen-$s.txt" |
 ./evaluate "$s" >"unresolved-$s.txt" 2>"eval-$s.txt"
