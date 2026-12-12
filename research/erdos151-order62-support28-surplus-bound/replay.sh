#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
scratch="$(mktemp -d)"
trap 'rm -r "$scratch"' EXIT
cd "$scratch"
for f in 8 9 10 11; do node "$here/atlas28-subcube.js" "$f" > "SIEVE-$f.log"; done
node "$here/atlas28.js" exterior > SIEVE-exterior.log
sed 's/\[12,-4\]/[12,4]/' "$here/atlas28-subcube.js" > atlas28-high12.js
node atlas28-high12.js 12 > HIGHBASE-12.log
node "$here/high-surplus.js" > HIGH.log
node "$here/parity-terminal.js" > PARITY.log
sha256sum -c "$here/EXPECTED.sha256"
diff -u "$here/HIGH.log" HIGH.log
diff -u "$here/PARITY.log" PARITY.log
if [[ "${DIRECT:-0}" == 1 ]]; then
 for f in 8 9 10 11; do node "$here/atlas28.js" "$f" | diff -u "SIEVE-$f.log" -; done
 sed 's/\[12,-4\]/[12,4]/' "$here/atlas28.js" > atlas28-high12-direct.js
 node atlas28-high12-direct.js 12 | diff -u HIGHBASE-12.log -
fi
