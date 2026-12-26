#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"${CXX:-c++}" -O3 -std=c++17 pairs.cpp -o "$d/pairs"
python3 primary.py "$d/pairs" > "$d/RUN.log"
diff -u RUN.log "$d/RUN.log"
python3 independent.py > "$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
