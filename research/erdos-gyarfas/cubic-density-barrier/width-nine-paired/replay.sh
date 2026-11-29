#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src=$PWD
sha256sum -c MANIFEST.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 window_emit.cpp -o "$tmp/emit"
"$cxx" -std=c++20 -O3 -Wall -Wextra check_window.cpp -o "$tmp/check"
cd "$tmp"
./emit 9 2200000 width9-pair.cert width9-pair.wit > SOLVER.log 2> solver-progress.log
sha256sum -c "$src/CERTIFICATE.sha256"
cmp SOLVER.log "$src/W9-CERT.log"
cmp width9-pair.wit "$src/width9-pair.wit"
./check 9 18 width9-pair.cert | tee CHECK.log
cmp CHECK.log "$src/W9-INDEPENDENT.log"
python3 "$src/literal.py" width9-pair.wit | tee LITERAL.log
cmp LITERAL.log "$src/LITERAL.log"
