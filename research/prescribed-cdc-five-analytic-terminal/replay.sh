#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
spec="$(realpath ../prescribed-cdc-five-packed-spec)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$base"/{CutSemantics,FluxSemantics,Tripod,ClosureBridge}.lean "$spec"/{ParityBridge,FivePaletteSemantics}.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in CutSemantics FluxSemantics Tripod ClosureBridge ParityBridge FivePaletteSemantics AmbientCatalogue RichPropagation FiveTerminalBridge; do
  "${LEAN_BIN:-lean}" -j1 -o "$m.olean" "$m.lean"
done
