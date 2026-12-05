#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
g++ -O3 -std=c++20 "$src/rank7-weight107-support-lift.cpp" -o ./lift
python3 "$src/rank7-weight107-fibre-profiles.py" --emit
for q in 18 17 16 15; do
  for orientation in first reversed; do
    while read -r line; do
      read -ra x <<<"$line"
      if [[ $orientation == first ]]; then
        ./lift "${x[@]}"
      else
        ./lift "${x[@]}" reverse
      fi
    done <"q$q-u107-auto.txt"
  done
done | tee lift.log
python3 - <<'PY'
from collections import Counter
from pathlib import Path
a=Counter()
for line in Path('lift.log').read_text().splitlines():
    s=line.split()
    assert s[0]=='q' and s[-2:] == ['four','0'], line
    assert int(s[s.index('topology')+1])>0
    a[tuple(s[:12])]+=1
assert len(a)==21 and set(a.values())=={2},a
print('COMPLETE: 21 exact cost profiles, each in two orientations, zero four-support matches')
PY
