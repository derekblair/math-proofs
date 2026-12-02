#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp ./*.py "$d/"
cd "$d"
src=$OLDPWD
python3 gen_breaks.py
diff -u "$src/breaks.txt" breaks.txt
c++ -std=c++17 -O3 "$src/exact10.cpp" -o exact10
c++ -std=c++17 -O3 "$src/exact.cpp" -o exact11
for v in 10 11; do
 set --
 for j in 0 1 2; do "./exact$v" "$j" 3 > "rows$v.$j" & set -- "$@" "$!"; done
 for pid; do wait "$pid"; done
done
cat rows10.[012] rows11.[012] | sort > REPLAY.log
diff -u "$src/REPLAY.log" REPLAY.log
awk '{a+=$2;b+=$3;c+=$4;n+=($4>0)} END{if(NR!=6480||a!=9882000||b!=10512||c!=9257||n!=1648)exit 1}' REPLAY.log
python3 - <<'PYT'
from itertools import product
from pathlib import Path
rows=[l.split() for l in Path('REPLAY.log').read_text().splitlines()]
words={''.join(t) for t in product('679XY','5679XY','5679XY','5679XY','5679XY')}
assert len(rows)==len(words) and {r[0] for r in rows}==words
for _,v,p,r,m in rows:
 a,b,c,z=map(int,(v,p,r,m))
 assert 0<=c<=b<=a and 0<=z<16 and bool(c)==bool(z)
PYT
for x in contiguous one many; do
 case "$x" in
  contiguous) script=smart11.py;;
  one) script=smart_wild.py;;
  many) script=smart_many.py;;
 esac
 set --
 for j in 0 1 2; do python3 "$script" "$j" 3 > "$x$j.log" 2> "$x$j.stats" & set -- "$@" "$!"; done
 for pid; do wait "$pid"; done
done
SCOPE_OUTPUT=scopes python3 normalize.py contiguous one many > counts
diff -u "$src/COUNTS.log" counts
diff -u "$src/SCOPES.log" scopes
cat counts
