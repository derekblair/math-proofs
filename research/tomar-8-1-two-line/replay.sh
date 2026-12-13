#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
PYTHONOPTIMIZE=0 python3 verify_witness.py | diff -u WITNESS-PYTHON.log -
PYTHONOPTIMIZE=0 python3 explicit_formula.py | diff -u WITNESS-FORMULA.log -
PYTHONOPTIMIZE=0 python3 generate_lean.py
sha256sum -c --quiet SHA256SUMS
./lean.sh -o WitnessData.olean WitnessData.lean
./lean.sh -o TwoLineProof.olean TwoLineProof.lean | diff -u TWO-LINE-LEAN.log -
