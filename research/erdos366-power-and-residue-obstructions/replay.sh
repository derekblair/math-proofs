#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${LEAN_BIN:-lean}" --stdin <power/Structural.lean | diff -u power/LEAN.log -
python3 -B residue/residue_families.py | diff -u residue/RESIDUES.log -
"${LEAN_BIN:-lean}" residue/Residues.lean | diff -u residue/RESIDUES.LEAN.log -
echo PASS
