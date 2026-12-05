#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
o="$(mktemp)"; trap 'rm -f "$o"' EXIT
python3 verify.py > "$o"
diff -u REPLAY.log "$o"
cat "$o"
