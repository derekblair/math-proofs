#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
atlas="$PWD/tokushige-91-four-row-length11-profiles.json"
prev="$PWD/../tokushige-six-91-cutoff/profile10-pilot.js"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
if [ "${FULL_ATLAS:-0}" = 1 ]; then
  (cd "$d"; node "$prev" > atlas-run.log)
  python3 -c 'import json,sys; f=json.load(open(sys.argv[1])); print(json.dumps(f,separators=(",",":")),end="")' "$d/profiles11.json" | diff -u "$atlas" -
fi
for tag in two-eleven all-heavy; do
  node "tokushige-31-$tag-control.js" "$atlas" > "$d/$tag.log"
  diff -u "tokushige-31-$tag-control.log" "$d/$tag.log"
done
python3 check-terminal.py | diff -u TERMINAL.log -
