#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
for f in Model Probability; do "${LEAN:-lean}" "$f.lean"; done
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
for mode in primary audit; do
 flag=""
 if test "$mode" = audit; then flag=-DAUDIT; fi
 "${CXX:-c++}" -O3 -std=c++20 $flag checked_probability.cpp -o "$temp/$mode"
 timeout "${MAX_SECONDS:-100}s" "$temp/$mode" 0 >"$temp/$mode.log"
 test "$(sha256sum "$temp/$mode.log" | cut -d' ' -f1)" = "$(cat SCORES.sha)"
 test "$(grep -c '^ROW ' "$temp/$mode.log")" = 1890
 test "$(grep '^ROW ' "$temp/$mode.log" | awk '{print $8}' | sort -n | tail -1)" = 1310720
done
cmp "$temp/primary.log" "$temp/audit.log"
tail -5 "$temp/primary.log"
