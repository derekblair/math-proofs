#!/bin/sh
set -eu
cd "$(dirname "$0")"
D=$PWD
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT HUP INT TERM
old="$D/../sumner-order26-deficit18-r13-heads"
old6="$D/../sumner-order26-deficit18-six-heads"
old15="$D/../sumner-order26-deficit18-fifteen-heads"
cd "$W"
cp "$old/GROUPS-H7.ndjson" "$old"/GROUPS-H8-*.ndjson "$old/QUEUE-FULL17.log" .
cp "$D/small-tournaments.cpp" .
python3 "$old15/make-classify-tail.py" "$old6/classify-six-heads.py" 17 > classify-safe-heads.py
python3 "$D/make-late.py"
python3 classify-safe-heads.py GROUPS-H8-*.ndjson > SAFE-AFTER-H8.log
python3 classify-late.py GROUPS-H8-*.ndjson > LATE-AFTER-H8.log
sha256sum -c "$D/LATE-CENSUS.sha256"
c++ -std=c++17 -O3 small-tournaments.cpp -o small-tournaments
./small-tournaments 9 > SMALL-TOURNAMENTS.log
cmp "$D/SMALL-TOURNAMENTS.log" SMALL-TOURNAMENTS.log
python3 "$D/make-final-scaffolds.py"
cmp "$D/final-scaffolds.cpp" final-scaffolds.cpp
c++ -std=c++17 -O3 final-scaffolds.cpp -o final-scaffolds
./final-scaffolds > FINAL-SCAFFOLDS.log
cmp "$D/FINAL-SCAFFOLDS.log" FINAL-SCAFFOLDS.log
python3 "$D/audit-scaffold-roles.py" > AUDIT-ROLES.log
cmp "$D/AUDIT-ROLES.log" AUDIT-ROLES.log
python3 "$D/finish-ledger.py" > FINAL-LEDGER.log
cmp "$D/FINAL-LEDGER.log" FINAL-LEDGER.log
python3 "$D/audit-final-ledger.py" GROUPS-H7.ndjson SAFE-AFTER-H8.log LATE-AFTER-H8.log final-scaffolds.cpp > ROOT-EXACT-ACCOUNTING.log
cmp "$D/ROOT-EXACT-ACCOUNTING.log" ROOT-EXACT-ACCOUNTING.log
tail -1 FINAL-LEDGER.log
echo ORDER26-HOST49-MARKED-DEFICIT18-EXACT-CLOSURE-PASS
