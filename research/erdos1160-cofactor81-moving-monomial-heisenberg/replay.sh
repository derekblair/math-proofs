#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node images.js
node finite.js
python3 mesh.py
python3 tail.py
