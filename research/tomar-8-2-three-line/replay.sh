#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
PYTHONOPTIMIZE=0 python3 verify_three.py | diff -u THREE-PYTHON.log -
PYTHONOPTIMIZE=0 python3 compact_three.py | diff -u THREE-COMPACT.log -
PYTHONOPTIMIZE=0 python3 generate_three_lean.py
sha256sum -c --quiet SHA256SUMS
./lean.sh -o ThreeWitnessData.olean ThreeWitnessData.lean
./lean.sh -o ThreeLineProof.olean ThreeLineProof.lean | diff -u THREE-LINE-LEAN.log -
