#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
test $# -eq 1
cap=$1
case "$(hostname -s | tr "[:upper:]" "[:lower:]")" in
 nibbles*) test "$cap" -eq 24576;;
 bakkie*) test "$cap" -eq 49152;;
 dominic*) half=$(awk "/^MemTotal:/ {print int((\$2+2047)/2048)}" /proc/meminfo); test "$cap" -ge "$half";;
 *) exit 1;;
esac
cache="$HOME/lean-cache/mathlib-d13f23b7/packages"
test "$(git -C "$cache/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
export LEAN_PATH="$(printf "%s:" "$cache"/*/.lake/build/lib/lean)"
~/.elan/bin/lean +leanprover/lean4:v4.34.1 -t0 -M"$cap" -j1 -T0 -DwarningAsError=true CarryBasic.lean
