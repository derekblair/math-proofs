#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
b=$(cat TARGET)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 mixed-support.py | cmp - MIXED-SUPPORT.log
python3 distinct.py "$b" >"$d/roster" 2>"$d/PRIMARY.log"
cmp PRIMARY.log "$d/PRIMARY.log"
(cd "$d"; sha256sum -c "$OLDPWD/ROSTER.sha256")
python3 distinct.py "$b" "$d/roster" 2>"$d/INDEPENDENT.log"
cmp INDEPENDENT.log "$d/INDEPENDENT.log"
python3 literal.py "$b" "$d/roster" | cmp - LITERAL.log
python3 action.py "$b" | cmp - ACTION.log
for c in scan alt;do
  "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
  cat DATA/"$c"-*.txt|base64 -d|gzip -dc >"$d/$c.log"
done
(cd "$d"; sha256sum -c "$OLDPWD/OUTPUT.sha256")
awk '{print NR-1,$0}' "$d/roster" >"$d/input"
"$d/scan" <"$d/input" >"$d/fresh-scan.log"
"$d/alt" <"$d/input" >"$d/fresh-alt.log"
for c in scan alt;do cmp "$d/$c.log" "$d/fresh-$c.log";done
python3 audit.py "$d/fresh-scan.log" "$d/fresh-alt.log" "$d/input" >"$d/AUDIT.log"
cmp AUDIT.log "$d/AUDIT.log"
echo PP12-F7-MIXED-COLD-PASS "$b"
