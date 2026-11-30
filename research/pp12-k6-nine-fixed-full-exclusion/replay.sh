#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 geometry.py | cmp - GEOMETRY.log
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
python3 join-all.py >"$d/JOIN.log"
diff -u JOIN.log "$d/JOIN.log"
awk '{print NR-1,$0}' "$d/roster" >"$d/input"
"$d/scan" <"$d/input" >"$d/fresh-scan.log"
"$d/alt" <"$d/input" >"$d/fresh-alt.log"
for c in scan alt;do diff -u "$d/$c.log" "$d/fresh-$c.log";done
python3 audit.py "$d/fresh-scan.log" "$d/fresh-alt.log" "$d/input" >"$d/AUDIT.log"
diff -u AUDIT.log "$d/AUDIT.log"
python3 profile-receipts.py "$d/roster" "$d/scan.log" "$d/alt.log" >"$d/PROFILE-RECEIPTS.log"
diff -u PROFILE-RECEIPTS.log "$d/PROFILE-RECEIPTS.log"
"${LEAN:-lean}" -j1 Cert.lean >"$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
