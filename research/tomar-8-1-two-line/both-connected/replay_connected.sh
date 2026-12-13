#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=0
python3 verify_pair.py
python3 generate_connected.py
./lean.sh -o ConnectedData.olean ConnectedData.lean
./lean.sh ConnectedProof.lean
