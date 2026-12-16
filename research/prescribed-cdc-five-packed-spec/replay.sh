#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
clos="$(realpath ../prescribed-cdc-robust-five-full-lean-closure)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$base"/{CutSemantics,FluxSemantics}.lean "$term"/{TerminalSound,TerminalMain}.lean "$clos"/ClosureProofCompute.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in CutSemantics FluxSemantics TerminalSound TerminalMain ClosureProofCompute ParityBridge FivePaletteSemantics FiveBitCodec ReferencePackedFork; do
    "${LEAN_BIN:-lean}" -o "$m.olean" "$m.lean"
done
