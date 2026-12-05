#!/usr/bin/env bash
set -euo pipefail
root=$PWD
mkdir -p native adaptive
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
g++ -std=c++20 -O3 scan.cpp -o "$t/scan"
printf '%s\n' 0 1 2 3 | xargs -P "${JOBS:-4}" -I% bash -c '"$1" "native/residue-$2.ndjson" "$2" 4 > "$3/scan-$2.log"' _ "$t/scan" % "$t"
for i in 0 1 2 3; do
    cmp "native/scan-$i.log" "$t/scan-$i.log"
    split -l 20000 -d -a 2 --additional-suffix=.ndjson "native/residue-$i.ndjson" "$t/res-$i-"
done
printf '%s\n' "$t"/*.ndjson | xargs -P "${JOBS:-4}" -I% bash -c 'name=$(basename "$1" .ndjson); node adaptive15.js "$1" 6 > "adaptive/$name.json"' _ %
sha256sum -c MANIFEST.sha256
node ATLAS.js > "$t/ATLAS.log"; cmp "$t/ATLAS.log" ATLAS.log
python3 global-canonical.py > "$t/GLOBAL.log"; cmp "$t/GLOBAL.log" GLOBAL.log
mkdir "$t/adaptive"
cp adaptive/*.json "$t/adaptive/"
(cd "$t"; python3 "$root/gather-wide.py" > WIDE-SUMMARY.log)
cmp "$t/WIDE.ndjson" WIDE.ndjson; cmp "$t/WIDE-SUMMARY.log" WIDE-SUMMARY.log
node adaptive15.js "$t/WIDE.ndjson" 8 > "$t/WIDE.json"; cmp "$t/WIDE.json" WIDE.json
python3 check.py
echo SUMNER-B15-HOST28-COMPACT-PASS
