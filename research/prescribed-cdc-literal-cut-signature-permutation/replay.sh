#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
b="$(realpath ../prescribed-cdc-robust-five)"
t="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
c="$(realpath ../prescribed-cdc-robust-five-full-lean-closure)"
wc="$(realpath ../prescribed-cdc-five-word-cut)"
p="$(realpath ../prescribed-cdc-five-verified-binding-plus)"
l="$(realpath ../prescribed-cdc-index-and-weights)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$b"/{CutSemantics,FluxSemantics,Tripod,ClosureBridge}.lean "$t"/{TerminalSound,TerminalMain}.lean "$c"/ClosureProofCompute.lean "$wc"/{EnvelopeBridge,CutReflect}.lean "$p"/{LabelTransport,PackedCutTransport}.lean "$l"/LiteralPermutations.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in CutSemantics FluxSemantics Tripod ClosureBridge TerminalSound TerminalMain ClosureProofCompute EnvelopeBridge CutReflect LabelTransport PackedCutTransport LiteralPermutations CutPackKernel CutMoveTest CutMoveBindFixed MkMovePM ActualMoveCut; do
  "${LEAN_BIN:-lean}" -j1 -o "$m.olean" "$m.lean"
done
