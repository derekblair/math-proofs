#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for x in full-quota-four no-mixed-smaller;do
 (cd "$x";sha256sum -c MANIFEST.sha256;bash check.sh | diff -u REPLAY.log -)
done
echo ROOT-EG-Q4-AND-NO-MIXED-EXACT-PASS
