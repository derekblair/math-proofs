#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
for c in scan alt; do
  "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
  cat DATA/"$c"-*.txt|base64 -d|gzip -dc >"$d/$c.log"
done
(cd "$d"; sha256sum -c "$OLDPWD/OUTPUT.sha256")
python3 count.py >"$d/roster" 2>"$d/CENSUS.log"
(cd "$d"; sha256sum -c "$OLDPWD/ROSTER.sha256")
diff -u CENSUS.log "$d/CENSUS.log"
python3 physical.py "$d/roster" >"$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
python3 join.py >"$d/JOINT.log"
diff -u JOINT.log "$d/JOINT.log"
awk '{print NR-1,$0}' "$d/roster" >"$d/input"
"$d/scan" <"$d/input" >"$d/fresh-scan.log"
"$d/alt" <"$d/input" >"$d/fresh-alt.log"
for c in scan alt;do diff -u "$d/$c.log" "$d/fresh-$c.log";done
python3 audit.py "$d/fresh-scan.log" "$d/fresh-alt.log" "$d/input" >"$d/AUDIT.log"
diff -u AUDIT.log "$d/AUDIT.log"
"${LEAN:-lean}" -j1 Cert.lean >"$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
