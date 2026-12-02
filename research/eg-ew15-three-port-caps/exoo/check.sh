#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
x=$(mktemp)
trap 'rm -f "$x"' EXIT
python3 verify_candidate.py > "$x"
diff -u CANDIDATE-REPLAY.log "$x"
head -n1 "$x"
