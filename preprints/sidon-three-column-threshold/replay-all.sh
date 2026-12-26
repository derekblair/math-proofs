#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD/certificates"
cap="${1:?specify authorized host memory cap in MiB}"
case "$(hostname -s | tr '[:upper:]' '[:lower:]')" in
 bakkie*) test "$cap" -eq 49152;;
 nibbles*) test "$cap" -eq 24576;;
 dominic*) half=$(awk '/^MemTotal:/ {print int(($2+2047)/2048)}' /proc/meminfo); test "$cap" -ge "$half";;
 *) echo "Unknown authorized host"; exit 1;;
esac
q8="$base/Brian-SidonQ8Exact-Lean-20261226-v1"
family="$base/Brian-SidonThreeColFamily-20261226-v1"
exact="$base/Brian-SidonThreeColExactClass-20261226-v2"
odd="$base/Brian-SidonOddJ-20261226-v1"
for d in "$q8" "$family" "$exact"; do (cd "$d"; bash replay.sh "$cap"); done
(cd "$odd"; bash replay.sh "$cap" "$exact")
(cd "$base/q8-cardinality-corollary"
 sha256sum -c MANIFEST.sha256
 cache="$HOME/lean-cache/mathlib-d13f23b7/packages"
 export LEAN_PATH="$q8/fresh:$(printf '%s:' "$cache"/*/.lake/build/lib/lean)"
 ~/.elan/bin/lean +leanprover/lean4:v4.34.1 -t0 -M"$cap" -j1 -T0 -DwarningAsError=true Q8Card79.lean > replay.log 2>&1
 cmp q8card79.log replay.log)
