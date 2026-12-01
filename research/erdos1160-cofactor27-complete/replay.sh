#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum -c SOURCE.sha256
node gl2-controls.js
node affine-generators.js
node chi-controls.js
(cd ../erdos1160-cofactor27-normal && bash replay.sh)
(cd exceptional-central && (node exact.js && node finite.js) | diff -u REPLAY.log -)
(cd exceptional-moving && sha256sum -c SOURCE.sha256 && (node finite.js; python3 mesh.py; python3 tail.py; python3 pairs.py) | diff -u REPLAY.log -)
printf '%s\n' PETER-FULL-COFACTOR27-EXACT-REPLAY-PASS
