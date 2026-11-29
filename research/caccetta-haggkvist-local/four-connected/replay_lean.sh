#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src=$PWD
sha256sum -c SHA256SUMS
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp "$src"/{lean_gen.py,verify.py,certs.json,Signatures.lean,Sound.lean,LEAF_SHA256} "$tmp/"
cd "$tmp"
python3 -B verify.py | diff - "$src/verification.log"
python3 -B lean_gen.py
sha256sum -c LEAF_SHA256
"${LEAN:-lean}" -j1 Signatures.lean | diff - "$src/signatures-lean.log"
"${LEAN:-lean}" -j1 LeafCertificates.lean | diff - "$src/lean.log"
if [[ -z "${LEAN_PATH:-}" ]]; then
  M="${MATHLIB_ROOT:?Set MATHLIB_ROOT to the compiled pinned Mathlib checkout, or set LEAN_PATH}"
  export LEAN_PATH="$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
fi
"${LEAN:-lean}" -j1 Sound.lean | diff - "$src/sound-lean.log"
echo "Exact Python and ordinary Lean checks passed"
