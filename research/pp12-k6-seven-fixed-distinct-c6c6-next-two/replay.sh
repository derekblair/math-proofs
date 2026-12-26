#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 supports.py | cmp - SUPPORTS.log
sh nine.sh | cmp - NINE.log
for c in scan alt;do "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c";done
root=$(pwd)
while read -r b n sk;do
 mkdir "$d/$b"
 sub="$d/$b"
 python3 distinct.py "$b" >"$sub/roster" 2>"$sub/PRIMARY.log"
 cmp "$b/PRIMARY.log" "$sub/PRIMARY.log"
 (cd "$sub"; sha256sum -c "$root/$b/ROSTER.sha256")
 python3 distinct.py "$b" "$sub/roster" 2>"$sub/INDEPENDENT.log"
 cmp "$b/INDEPENDENT.log" "$sub/INDEPENDENT.log"
 python3 literal.py "$b" "$sub/roster" "$n" "$sk" | cmp - "$b/LITERAL.log"
 python3 action.py "$b" | cmp - "$b/ACTION.log"
 for c in scan alt;do cat "$b/DATA/$c"-*.txt|base64 -d|gzip -dc >"$sub/$c.log";done
 (cd "$sub"; sha256sum -c "$root/$b/OUTPUT.sha256")
 awk '{print NR-1,$0}' "$sub/roster" >"$sub/input"
 "$d/scan" <"$sub/input" >"$sub/fresh-scan.log"
 "$d/alt" <"$sub/input" >"$sub/fresh-alt.log"
 for c in scan alt;do cmp "$sub/$c.log" "$sub/fresh-$c.log";done
 python3 audit.py "$sub/fresh-scan.log" "$sub/fresh-alt.log" "$sub/input" >"$sub/AUDIT.log"
 cmp "$b/AUDIT.log" "$sub/AUDIT.log"
 echo PP12-F7-DISTINCT-C6C6-COHORT-COLD-PASS "$b"
done <TARGETS
