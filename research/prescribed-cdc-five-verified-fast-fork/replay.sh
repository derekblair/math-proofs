#!/usr/bin/env bash
set -euo pipefail
profile="$(realpath "${1:?verified profile catalogue file required}")"
lower="${2:-0}"
upper="${3:-32}"
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-five-word-cut)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
clos="$(realpath ../prescribed-cdc-robust-five-full-lean-closure)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$base"/{WordFluxProof,WordRows,LowTableAudit,LowConvolution,HighConvolution,WordTau}.lean \
    "$term"/{TerminalSound.lean,TerminalMain.lean,PROFILES.sha256} "$clos"/ClosureProofCompute.lean "$w/"
cp -- "$profile" "$w/profiles.txt"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
sha256sum -c PROFILES.sha256
compute=(TerminalSound TerminalMain ClosureProofCompute WordFluxProof WordRows LowTableAudit LowConvolution HighConvolution WordTau FastWordCompute FastProofShard FastProofCLI)
for m in "${compute[@]}"; do
    "${LEAN_BIN:-lean}" -o "$m.olean" -c "$m.c" "$m.lean"
done
for m in DenseRows FastWordRows; do
    "${LEAN_BIN:-lean}" -o "$m.olean" "$m.lean"
done
"${LEANC_BIN:-leanc}" -O3 "${compute[@]/%/.c}" -o compiled-closure
./compiled-closure "${MODE:-proof}" profiles.txt "$lower" "$upper"
