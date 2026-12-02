#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp ./*.py ./REPLAY.log "$d/"
cd "$d"
python3 gen_breaks.py
c++ -std=c++17 -O3 "$OLDPWD/exact.cpp" -o exact
pids=""
for j in 0 1 2; do ./exact "$j" 3 > "rows$j" & pids="$pids $!"; done
for pid in $pids; do wait "$pid"; done
cat rows[012] | sort > corr
diff -u REPLAY.log corr
diff -u "$OLDPWD/breaks.txt" breaks.txt
pids=""
for j in 0 1 2; do python3 csp_two.py "$j" 3 > "residual$j" 2> "stat$j" & pids="$pids $!"; done
for pid in $pids; do wait "$pid"; done
test "$(cat residual[012] | wc -l)" -eq 0
python3 - <<'PY'
from pathlib import Path
import ast
n=k=p=0
for j in range(3):
 lines=Path(f'stat{j}').read_text().splitlines()
 assert lines[-1]==f"Counter({{'patterns completed': {(92,93,92)[j]}, 'models': 0}})"
 for l in lines:
  if l.startswith('('):
   a=ast.literal_eval(l[l.index('{'):l.index('}')+1]);n+=a.get('nodes',0);k+=a.get('killed',0)
  p+=l.startswith('#')
assert (p,n,k)==(277,17856,8553)
print('checked break patterns, after-propagation nodes, partial-witness prunes: ',p,n,k)
print('residual schedules: 0')
PY
