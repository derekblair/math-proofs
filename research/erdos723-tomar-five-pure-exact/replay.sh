#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
diff -r charts factor/charts
python3 -I audit_ambient.py | diff -u AMBIENT.log -
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
c++ -std=c++20 -O3 ambient.cpp -o "$d/ambient"
export d
seq -w 1 15 | xargs -P "${JOBS:-3}" -I '{}' sh -ec '"$d/ambient" < "charts/$1.txt" > "$d/$1.log"' sh '{}'
for i in $(seq -w 1 15); do diff -u "ambient-logs/$i.log" "$d/$i.log"; done
sh factor/replay.sh 00
python3 -I literal/recognize_pg33.py literal/candidate.txt | diff -u literal/PG33.log -
