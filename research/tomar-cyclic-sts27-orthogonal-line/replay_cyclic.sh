#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=0
ORIG="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
cp gen_cyclic.py cyclic_res.cpp cyclic_unrestricted.cpp cyclic_certificate.cpp gen_cyclic_lean.py verify_cyclic_trace.py "$W/"
cd "$W"
python3 gen_cyclic.py
for x in cyclic_res cyclic_unrestricted cyclic_certificate; do
  "${CXX:-g++}" -std=c++20 -O3 "$x.cpp" -o "$x"
done
for i in {0..7}; do
 p="cyclic$i"
 ./cyclic_res "$p.sts" "$p.kts" > "$p.resolutions"
 ./cyclic_unrestricted "$p.sts" /dev/null all > "$p.unrestricted"
 ./cyclic_certificate "$p.sts" /dev/null > "$p.cert"
done
python3 verify_cyclic_trace.py
python3 gen_cyclic_lean.py > CyclicBlocker.lean
cmp CyclicBlocker.lean "$ORIG/CyclicBlocker.lean"
"${LEAN:-lean}" CyclicBlocker.lean
