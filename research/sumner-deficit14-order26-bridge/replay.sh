#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
packet=$PWD
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
cat DATA/archive-*.txt|base64 -d >"$t/source.tar.gz"
cd "$t"
sha256sum -c "$packet/ARCHIVE.sha256"
tar xzf source.tar.gz --no-same-owner --no-same-permissions
for f in PROOF.md check.py; do cmp "$packet/$f" "$f"; done
sha256sum -c MANIFEST.sha256
mkdir scratch
TMPDIR="$t/scratch" bash replay.sh "$@" >replayed
tail -4 replayed
grep -x 'Strict 161,950,104 reversal classes after minus-three; 200,266,501 qualifying.' replayed
echo SUMNER-ORDER26-DEFICIT14-COMPLETE-PASS
