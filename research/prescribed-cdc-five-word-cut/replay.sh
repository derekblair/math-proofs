#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
clos="$(realpath ../prescribed-cdc-robust-five-full-lean-closure)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$base"/{CutSemantics,FluxSemantics,Tripod,ClosureBridge}.lean "$term"/{TerminalSound,TerminalMain}.lean "$clos"/ClosureProofCompute.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in CutSemantics FluxSemantics Tripod ClosureBridge EnvelopeBridge; do
    "${LEAN_BIN:-lean}" -o "$m.olean" "$m.lean"
done
for m in TerminalSound TerminalMain ClosureProofCompute WordFluxProof LowTableAudit; do
    "${LEAN_BIN:-lean}" -o "$m.olean" -c "$m.c" "$m.lean"
done
"${LEANC_BIN:-leanc}" -O3 -shared -fPIC -DLEAN_EXPORTING \
    TerminalSound.c TerminalMain.c ClosureProofCompute.c WordFluxProof.c LowTableAudit.c -o libTripodLowTables.so
"${LEAN_BIN:-lean}" --load-dynlib=./libTripodLowTables.so -o LowTableLiteral.olean LowTableLiteral.lean
for m in WordRows LowConvolution HighConvolution WordTau CutReflect CutLeafLiteral; do
    "${LEAN_BIN:-lean}" -o "$m.olean" "$m.lean"
done
