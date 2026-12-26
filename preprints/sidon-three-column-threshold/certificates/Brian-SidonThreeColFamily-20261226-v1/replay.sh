#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
test $# -eq 1
cap=$1
case "$(hostname -s | tr '[:upper:]' '[:lower:]')" in
 bakkie*) test "$cap" -ge 49152;;
 nibbles*) test "$cap" -ge 24576;;
 dominic*) half=$(awk '/^MemTotal:/ {print int(($2+2047)/2048)}' /proc/meminfo); test "$cap" -ge "$half";;
 *) echo "Unknown authorized host"; exit 1;;
esac
sha256sum -c MANIFEST.sha256
mkdir -p build replay-logs
cache="$HOME/lean-cache/mathlib-d13f23b7/packages"
export LEAN_PATH="$PWD/build:$(printf "%s:" "$cache/"*/.lake/build/lib/lean)"
cd src
for m in Base Set Family Compare; do
  nice -n 19 ~/.elan/bin/lean +leanprover/lean4:v4.34.1 -t0 -M"$cap" -j1 -T0 -DwarningAsError=true -o "../build/ThreeCol$m.olean" "ThreeCol$m.lean" > "../replay-logs/$m.log" 2>&1
  cmp "../author-logs/${m,,}.log" "../replay-logs/$m.log"
done
