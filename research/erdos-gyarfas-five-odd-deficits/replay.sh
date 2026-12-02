#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 domain_audit.py
c++ -O3 -Wall -Wextra -Werror -std=c++20 -shared -fPIC path_backend.cpp -o path_backend.so
jobs="${1:-4}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
pids=()
for ((i=0;i<jobs;i++)); do
  python3 odd_deficit.py "$i" "$jobs" > "$tmp/s$i.log" &
  pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
sort -n "$tmp"/s*.log > "$tmp/FULL.log"
cmp "$tmp/FULL.log" EXPECTED.log
python3 - "$tmp/FULL.log" <<'PY'
from ast import literal_eval
from pathlib import Path
from sys import argv
from odd_deficit import domain
rows=[]
for r in Path(argv[1]).read_text().splitlines():
    i,rest=r.split(' ',1)
    spectrum,outcome=rest.split(') (',1)
    S=literal_eval(spectrum+')')
    got,states=literal_eval('('+outcome)
    rows.append((int(i),S,got,states))
assert [i for i,_,_,_ in rows]==list(range(384))
assert [S for _,S,_,_ in rows]==list(domain())
assert not any(got for _,_,got,_ in rows)
print("Exactly verified: 384 profiles,",sum(n for *_,n in rows),"states; zero covers.")
PY
pids=()
for i in 0 19 20 63 127 383; do
  python3 odd_deficit.py "$i" 384 pure > "$tmp/check$i.log" &
  pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid"; done
sort -n "$tmp"/check*.log > "$tmp/checks.log"
awk '$1==0 || $1==19 || $1==20 || $1==63 || $1==127 || $1==383' EXPECTED.log > "$tmp/expected-checks.log"
cmp "$tmp/checks.log" "$tmp/expected-checks.log"
echo "Pure and native kernels agree on all six independent controls."
