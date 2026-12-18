#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
x=$(mktemp)
trap 'rm -f "$x"' EXIT HUP INT TERM
python3 two-obstructions.py ../sparse-eight-edge-pattern-count/CENSUS.log ../sparse-p11-k5-same-input-isolation/INV.log >"$x"
cmp "$x" OVERLAP.log
tail -1 "$x"
