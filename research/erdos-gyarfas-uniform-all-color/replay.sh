#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
packet=$PWD
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf -- "$t"' EXIT
(cd uniform; sha256sum -c SOURCE.sha256; python3 verify.py >"$t/main"; python3 semantic.py >"$t/semantic")
cmp uniform/EXACT.log "$t/main"
cmp uniform/INDEPENDENT.log "$t/semantic"
for n in pilot mono; do
 mkdir "$t/$n"
 cat "$n"/DATA/archive-*.txt | base64 -d >"$t/$n/source.tar.gz"
 (cd "$t/$n"; sha256sum -c "$packet/$n/ARCHIVE.sha256"
  tar xzf source.tar.gz --no-same-owner --no-same-permissions
  sha256sum -c SOURCE.sha256
  python3 verify.py >fresh
  cmp EXACT.log fresh
  cmp "$packet/$n/EXACT.log" fresh
  tail -1 fresh)
done
tail -3 "$t/main"
tail -1 "$t/semantic"
echo EG-UNIFORM-CORRECTED-COMPOSITE-PASS
