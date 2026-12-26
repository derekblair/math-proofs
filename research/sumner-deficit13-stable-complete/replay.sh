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
for f in PROOF.md UNIFIED-COLD.log high/PROOF.md; do cmp "$f" "$packet/$f"; done
sha256sum -c MANIFEST.sha256
mkdir scratch
export TMPDIR="$t/scratch"
for n in high low; do
  (cd "$n"; sha256sum -c SOURCE.sha256; sha256sum -c REPLAY.sha256)
  bash "$n/replay.sh" "$@"
done >replayed
grep -x 'Unified add: 6486216 combined: 38316397' replayed
echo SUMNER-STABLE-DEFICIT13-COMPLETE-PASS
