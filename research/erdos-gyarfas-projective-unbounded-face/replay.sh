#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
a=$(mktemp -d)
trap 'rm -rf "$a"' EXIT HUP INT TERM
python3 verify_wheels.py > "$a/WHEELS.log"
diff -u WHEELS.log "$a/WHEELS.log"
"${LEAN:-lean}" Arithmetic.lean > "$a/LEAN.log"
diff -u LEAN.log "$a/LEAN.log"
cat "$a/WHEELS.log"
echo CAPFREE-EG-EXACT-REPLAY-PASS
