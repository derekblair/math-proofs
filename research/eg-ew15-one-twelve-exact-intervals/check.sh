#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.py PREREQUISITES.sha256 GENERATED.sha256 "$d/"
cp ../eg-ew15-all-local-eleven/REPLAY.log "$d/MAX11.log"
cp ../eg-ew15-one-twelve-quintet-table/REPLAY.log "$d/ONE12.log"
base64 -d ../eg-ew15-one-twelve-type-csp/REPLAY.log.gz.b64 | gzip -dc > "$d/BASELINE-SCOPES.log"
c++ -std=c++17 -O3 exact.cpp -o "$d/exact"
cd "$d"; src=$OLDPWD
sha256sum -c PREREQUISITES.sha256
set --
for j in 0 1 2;do timeout 360 ./exact "$j" 3 > "raw$j" & set -- "$@" "$!";done
for pid;do wait "$pid";done
cat raw[012] | grep -v '^SIG ' | sort > QUINTETS.log
cat raw[012] | grep '^SIG ' | sort > SIGNATURES.log
cmp ONE12.log QUINTETS.log
grep -E " (QUINTETS|SIGNATURES)\.log$" GENERATED.sha256 | sha256sum -c
python3 audit.py > signature-audit
diff -u "$src/SIGNATURE-AUDIT.log" signature-audit
python3 gen.py > breaks.txt
diff -u "$src/breaks.txt" breaks.txt
set --
for j in 0 1 2;do timeout 360 python3 rich.py "$j" 3 > "scope$j" 2> "stat$j" & set -- "$@" "$!";done
for pid;do wait "$pid";done
cat scope[012] | sort -k1,1n -k3,3n > SCOPES.log
sha256sum -c GENERATED.sha256
timeout 360 python3 correlation.py > summary
diff -u "$src/SUMMARY.log" summary
cat signature-audit summary
