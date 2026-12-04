#!/usr/bin/env bash
set -euo pipefail
cxx=${CXX:-c++}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 w136-m19-sixside-low-1923.py >"$tmp/short-side.log"
python3 - "$tmp/short-side.log" <<'PY'
from ast import literal_eval
from pathlib import Path
import sys
rows=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    k,T=line.split(" ",1)
    k=int(k)
    for d,w in ((156,27),(158,24)):
        if k>w:continue
        for r,u,phase,data in literal_eval(T):
            for p in range(w-k+1):
                v=128+w-3*p-u
                if 0<=v<=128: rows.append((w-p-k,v,r,u>>(7-r),p,len(rows),d))
expected=[tuple(map(int,l.split())) for l in Path("w136-m19-s13-1933.targets").read_text().splitlines()]
assert rows==expected and len(rows)==349
print("349 target rows regenerated from exact small-side screen")
PY
"$cxx" -O3 -std=c++20 w136-m19-opposite-smallshape-filter-1935.cpp -o "$tmp/bank"
"$tmp/bank" 5 15 w136-m19-s13-1933.targets w136-m19-global-profiles-1933.txt >"$tmp/stdout" 2>"$tmp/stderr"
test "$(wc -l <"$tmp/stdout")" -eq 1
grep -Fx 'terminal size 13 unsigned 13201 signed 5728 scalar 15057 geometry 0' "$tmp/stdout"
grep -Fx 'ambient-rank-mask 0 13022' "$tmp/stderr"
grep -Fx 'ambient-rank-mask 170 179' "$tmp/stderr"
