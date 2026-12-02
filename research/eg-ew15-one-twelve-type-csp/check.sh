#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.py PREREQUISITES.sha256 "$d/"
cp ../eg-ew15-all-local-eleven/REPLAY.log "$d/MAX11.log"
cp ../eg-ew15-one-twelve-quintet-table/REPLAY.log "$d/ONE12.log"
cd "$d"; src=$OLDPWD
sha256sum -c PREREQUISITES.sha256
python3 gen.py > breaks.txt
diff -u "$src/breaks.txt" breaks.txt
set --
for j in 0 1 2; do timeout 360 python3 -u csp.py "$j" 3 1 > "row$j" 2> "stat$j" & set -- "$@" "$!"; done
for pid; do wait "$pid"; done
cat row[012] | sort -k1,1n -k3,3n > REPLAY.log
base64 -d "$src/REPLAY.log.gz.b64" | gzip -dc > original-receipt.log
diff -u original-receipt.log REPLAY.log
python3 summary.py > summary
diff -u "$src/SUMMARY.log" summary
python3 sample.py > sample
diff -u "$src/SAMPLE.log" sample
cat summary
