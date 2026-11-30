#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 check.py
"${LEAN:-lean}" EssentialTriangles.lean
