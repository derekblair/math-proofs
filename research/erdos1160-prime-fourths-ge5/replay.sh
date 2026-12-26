#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node finite-625.js
node finite-2401.js
node finite-uniform.js
python3 mesh.py
python3 tail.py
