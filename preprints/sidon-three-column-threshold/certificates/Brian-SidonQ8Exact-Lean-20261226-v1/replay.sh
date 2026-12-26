#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
cap="${1:?usage: bash replay.sh MEMORY_MIB}"
case "$(hostname -s)" in
 bakkie) test "$cap" = 49152 ;;
 nibbles) test "$cap" = 24576 ;;
 dominic) test "$cap" -ge 32768 ;;
esac
test "$cap" -ge 16384
sha256sum -c MANIFEST.sha256
cache="${LEAN_CACHE:-$HOME/lean-cache/mathlib-d13f23b7/packages}"
test "$(git -C "$cache/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean="$HOME/.elan/bin/lean"
"$lean" +leanprover/lean4:v4.34.1 --version | grep 4.34.1
mkdir fresh
export LEAN_PATH="$PWD/fresh:$(printf '%s:' "$cache"/*/.lake/build/lib/lean)"
ulimit -c 0
while read -r f log; do
 (cd src; "$lean" +leanprover/lean4:v4.34.1 -t0 -M"$cap" -j1 -T0 -DwarningAsError=true -o "../fresh/$f.olean" "$f.lean" > "../fresh/$f.log" 2>&1)
 if grep -Eq 'error:|warning:|sorryAx' "fresh/$f.log"; then cat "fresh/$f.log"; exit 1; fi
 cmp "fresh/$f.log" "author-logs/$log"
 echo "$f PASS"
done < modules.txt
grep -h 'depends on axioms:' fresh/*.log | wc -l

