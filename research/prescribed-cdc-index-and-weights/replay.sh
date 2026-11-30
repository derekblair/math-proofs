#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
b="$(realpath ../prescribed-cdc-robust-five)"
g="$(realpath ../prescribed-cdc-generic-mark-merge)"
t="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$b"/{CutSemantics,FluxSemantics,Tripod,ClosureBridge}.lean "$g"/MergeLabels.lean "$t"/{TerminalSound,TerminalMain}.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in CutSemantics FluxSemantics Tripod ClosureBridge MergeLabels TerminalSound TerminalMain LiteralPermutations WeightDominance; do
  "${LEAN_BIN:-lean}" -j1 -o "$m.olean" "$m.lean"
done
