#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for d in heptagon-and-homogeneous full-quota-three; do
  (cd "$d"; sha256sum -c MANIFEST.sha256; bash check.sh | diff -u REPLAY.log -)
done
echo ROOT-EG-ALL-Q3-EXACT-PASS
