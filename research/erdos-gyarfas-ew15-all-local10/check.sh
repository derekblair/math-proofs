#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp ./*.py ./REPLAY.log "$d/"
cd "$d"
src=$OLDPWD
python3 gen_breaks.py
diff -u "$src/breaks.txt" breaks.txt
c++ -std=c++17 -O3 "$src/exact.cpp" -o exact
set --
for j in 0 1 2; do ./exact "$j" 3 > "rows$j" & set -- "$@" "$!"; done
for pid; do wait "$pid"; done
cat rows[012] | sort > corr
diff -u REPLAY.log corr
for x in contiguous one many; do
 case "$x" in
  contiguous) script=smart.py;;
  one) script=smart_wild.py;;
  many) script=smart_many.py;;
 esac
 set --
 for j in 0 1 2; do python3 "$script" "$j" 3 > "$x$j.log" 2> "$x$j.stats" & set -- "$@" "$!"; done
 for pid; do wait "$pid"; done
done
python3 normalize.py contiguous one many > counts
diff -u "$src/COUNTS.log" counts
cat counts
