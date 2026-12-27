#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
test $# -eq 2
cap=$1
prior=$(realpath "$2")
case "$(hostname -s | tr '[:upper:]' '[:lower:]')" in
 bakkie*) test "$cap" -eq 49152;;
 nibbles*) test "$cap" -eq 24576;;
 dominic*) half=$(awk '/^MemTotal:/ {print int(($2+2047)/2048)}' /proc/meminfo); test "$cap" -ge "$half";;
 *) echo "Unknown authorized host"; exit 1;;
esac
sha256sum -c MANIFEST.sha256
(cd "$prior"; sha256sum -c MANIFEST.sha256; test -f build/Rigidity.olean)
mkdir -p build replay-logs
cache="$HOME/lean-cache/mathlib-d13f23b7/packages"
test "$(git -C "$cache/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
export LEAN_PATH="$PWD/build:$prior/build:$(printf "%s:" "$cache/"*/.lake/build/lib/lean)"
cd src
for pair in OddJ:oddj OddTile:oddtile; do
 m=${pair%:*}; n=${pair#*:}
 nice -n 19 ~/.elan/bin/lean +leanprover/lean4:v4.34.1 -t0 -M"$cap" -j1 -T0 -DwarningAsError=true -o "../build/$m.olean" "$m.lean" > "../replay-logs/$n.log" 2>&1
 cmp "../author-logs/$n.log" "../replay-logs/$n.log"
done
