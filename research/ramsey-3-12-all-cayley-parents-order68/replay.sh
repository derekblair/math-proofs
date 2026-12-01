#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for pair in '16 34' '4 42';do
 set -- $pair
 c++ -std=c++20 -O3 -DACT="$1" -DMCLS="$2" -DKLEIN=0 nonabel.cpp -o "$work/n$1"
 c++ -std=c++20 -O3 -DACT="$1" -DMCLS="$2" -DKLEIN=0 nonabelcross.cpp -o "$work/x$1"
 "$work/n$1" > "$work/n$1.txt"
 "$work/x$1" > "$work/x$1.txt"
done
c++ -std=c++20 -O3 -DACT=16 -DMCLS=51 -DKLEIN=1 nonabel3.cpp -o "$work/n3"
c++ -std=c++20 -O3 kleincross.cpp -o "$work/x3"
"$work/n3" > "$work/n3.txt"
"$work/x3" > "$work/x3.txt"
python3 roster.py "$work/n16.txt" "$work/n4.txt" "$work/n3.txt" "$work/x16.txt" "$work/x4.txt" "$work/x3.txt"
for mask in 444744226 444793392 2329420832; do
 c++ -O3 -std=c++20 -DMASK="${mask}ULL" pbnonabel.cpp -o "$work/o"
 printf 'Nontrivial C4 action mask %s: ' "$mask"
 "$work/o"
done
while IFS= read -r mask; do
 c++ -O3 -std=c++20 -DMASK="${mask}ULL" pbklein.cpp -o "$work/o"
 printf 'Klein action mask %s: ' "$mask"
 "$work/o"
done < klein-overlap-masks.txt
