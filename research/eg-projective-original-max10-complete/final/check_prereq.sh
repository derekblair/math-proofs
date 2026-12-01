#!/bin/sh
set -eu
cd "$(dirname "$0")"
src="$PWD"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp geom.py glue_native.py cycle_fast.c x0_triples.py x0_lower_focus.py "$scratch/"
cd "$scratch"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
python3 x0_triples.py
diff -u "$src/x0-rim-triples.json" x0-rim-triples.json
python3 x0_lower_focus.py P Q > x0_lower_focus_pq.log
diff -u "$src/x0_lower_focus_pq.log" x0_lower_focus_pq.log
