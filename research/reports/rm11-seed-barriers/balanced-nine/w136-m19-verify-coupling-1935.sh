#!/usr/bin/env bash
set -euo pipefail
cxx=${CXX:-c++}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$cxx" -O3 -std=c++20 w136-m19-opposite-smallshape-filter-1935.cpp -o "$tmp/bank"
touch "$tmp/no-targets"
M19_UNSIGNED_ONLY=1 "$tmp/bank" 5 15 "$tmp/no-targets" w136-m19-global-profiles-1933.txt >"$tmp/stdout" 2>"$tmp/stderr"
grep -Fx 'terminal size 13 unsigned 13201 signed 0 scalar 0 geometry 0' "$tmp/stdout"
test "$(grep -c '^ambient-rank-mask ' "$tmp/stderr")" = 2
grep -Fx 'ambient-rank-mask 0 13022' "$tmp/stderr"
grep -Fx 'ambient-rank-mask 170 179' "$tmp/stderr"
