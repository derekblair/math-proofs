#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 verify.py > "$d/RUN.log"
diff -u RUN.log "$d/RUN.log"
"${LEAN:-lean}" Bound.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
