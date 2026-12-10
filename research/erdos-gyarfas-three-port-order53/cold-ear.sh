#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d .cold-ear.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
export tmp
for run in ear-plain ear-cached; do
 case "$run" in
  ear-plain) s=suffix53-ear-distance.js ;;
  ear-cached) s=suffix53-ear-distance-cache.js ;;
 esac
 export s
 find "$run" -type f -name '*.log' -print0 | xargs -0 -P4 -n1 sh -ec '
   p=$1
   args=$(python3 -c '"'"'import sys,json; a=json.load(open(sys.argv[1]))["rows"][0];print(*(a[k] for k in ("mL","mR","t","first","past")))'"'"' "$p")
   node "$s" $args > "$tmp/${p##*/}"
   cmp "$p" "$tmp/${p##*/}"
 ' sh
done
python3 ear-audit.py | diff -u EAR-AUDIT.log -
