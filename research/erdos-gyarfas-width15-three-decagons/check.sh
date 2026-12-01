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
for j in 0 1 2; do python3 csp_three.py "$j" 3 > "models$j" 2> "stat$j" & pids="$pids $!"; done
for pid in $pids; do wait "$pid"; done
cat models[012] > models
diff -u "$OLDPWD/MODELS.log" models
pids=""
for j in 0 1 2; do python3 global_weld_fast.py < "models$j" > "q$j" & pids="$pids $!"; done
for pid in $pids; do wait "$pid"; done
cat q[012] > quotients
diff -u "$OLDPWD/QUOTIENTS.log" quotients
python3 - <<'PY'
from pathlib import Path
import ast
n=k=p=0
for j in range(3):
 lines=Path(f'stat{j}').read_text().splitlines()
 for l in lines:
  if l.startswith('('):
   a=ast.literal_eval(l[l.index('{'):l.index('}')+1]);n+=a.get('nodes',0);k+=a.get('killed',0)
  p+=l.startswith('#')
assert (p,n,k)==(347,122397,64701)
m=[x.split() for x in Path('quotients').read_text().splitlines()]
assert len(m)==54 and all(x[3]=='False' for x in m) and sum(int(x[4]) for x in m)==1253
print('checked break patterns, after-propagation nodes, partial-witness prunes:',p,n,k)
print('54 remaining schedules, 1253 checked quotient states, no unresolved branch')
PY
