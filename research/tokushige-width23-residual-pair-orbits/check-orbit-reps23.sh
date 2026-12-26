#!/bin/bash
set -euo pipefail
n=$1; w=${n%%-*}; a=${w%x*}; b=${w#*x}; c=$((23-a-b))
in="orbit-reps23-chunks/$n.input"; len=$(($(wc -l < "$in")-1))
dir=orbit-reps23-chunks/results; mkdir -p "$dir"; out="$dir/$n.log"
if test -f "$out" && grep -q "^inputs $len combinations .* unresolved [0-9][0-9]* digest [0-9][0-9]*$" "$out"; then exit 0; fi
./complete23-no11-bitset "atlas/ATLAS$a.bin" "atlas/ATLAS$b.bin" "atlas/ATLAS$c.bin" "$a" "$b" "$in" > "$out.tmp"
grep -q "^inputs $len combinations .* unresolved [0-9][0-9]* digest [0-9][0-9]*$" "$out.tmp"
mv "$out.tmp" "$out"
