#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d .replay91.XXXXXXXX)
trap 'rm -rf "$d"' EXIT
cp profile10-pilot.js compatibility32-triplets.js six-block32.js verify32.py "$d"
(cd "$d"
 node profile10-pilot.js > profile10-pilot.log
 node --max-old-space-size=1024 compatibility32-triplets.js > compatibility32-triplets.log
 node six-block32.js > six-block32.log
 python3 verify32.py > VERIFY.log
)
for f in profile10-pilot.log compatibility32-triplets.log six-block32.log VERIFY.log no-cross-triple.json six-block32-witnesses.json; do
 cmp "$f" "$d/$f"
done
