#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp *.py *.lean *.json *.log "$scratch/"
cd "$scratch"
export PYTHONDONTWRITEBYTECODE=1
python3 recoordinate.py THREE-WITNESS.json 1 > ROOT1.json
python3 recoordinate.py THREE-WITNESS.json 2 > ROOT2.json
python3 packets.py | diff -u EXACT.log -
python3 joint.py THREE-WITNESS.json | diff -u JOINT0.log -
python3 joint.py ROOT1.json | diff -u JOINT1.log -
python3 joint.py ROOT2.json | diff -u JOINT2.log -
python3 independent.py THREE-WITNESS.json | diff -u INDEPENDENT.log -
python3 independent.py ROOT1.json | diff -u INDEP1.log -
python3 independent.py ROOT2.json | diff -u INDEP2.log -
python3 generate_controls.py | diff -u PYTHON-WITNESS.log -
python3 isomorphism.py | diff -u ISO.log -
python3 affine_map.py | diff -u AFFINE.log -
if [[ "${CHECK_LEAN:-0}" = 1 ]]; then lean FibreWitnesses.lean | diff -u LEAN.log -; fi
echo 'Independent exact split-family replay passed'
