#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
clos="$(realpath ../prescribed-cdc-robust-five-full-lean-closure)"
spec="$(realpath ../prescribed-cdc-five-packed-spec)"
word="$(realpath ../prescribed-cdc-five-word-cut)"
fast="$(realpath ../prescribed-cdc-five-verified-fast-fork)"
binding="$(realpath ../prescribed-cdc-five-verified-binding-plus)"
analytic="$(realpath ../prescribed-cdc-five-analytic-terminal)"
tr="$(realpath ../prescribed-cdc-five-terminal-reflection)"
merge="$(realpath ../prescribed-cdc-generic-mark-merge)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$tr"/*.lean "$merge"/*.lean "$binding"/*.lean "$analytic"/*.lean "$base"/{CutSemantics,FluxSemantics,Tripod,ClosureBridge}.lean \
    "$term"/{TerminalSound,TerminalMain}.lean "$clos"/ClosureProofCompute.lean \
    "$spec"/{ParityBridge,FivePaletteSemantics,FiveBitCodec,ReferencePackedFork}.lean \
    "$word"/{EnvelopeBridge,CutReflect,WordFluxProof,WordRows,LowTableAudit,LowConvolution,HighConvolution,WordTau}.lean \
    "$fast"/{DenseRows,FastWordCompute,FastWordRows}.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
modules=(CutSemantics FluxSemantics Tripod ClosureBridge EnvelopeBridge TerminalSound TerminalMain ClosureProofCompute
    ParityBridge FivePaletteSemantics FiveBitCodec ReferencePackedFork
    WordFluxProof WordRows LowTableAudit LowConvolution HighConvolution WordTau DenseRows FastWordCompute FastWordRows
    CutReflect PackedMap WordXorSpec WordForkBinding ActualPackedFork LabelTransport PackedCutTransport PackedCardinality CheckedRootRecurrence PackedLabelTransport AmbientCatalogue RichPropagation FiveTerminalBridge LiteralRichReflection TerminalReflection MergeLabels TwoLabelKernel MergeDemand LiteralPeriod FiveToFour PackedPairPeriod PeriodReject)
for m in "${modules[@]}"; do "${LEAN_BIN:-lean}" -j1 -o "$m.olean" "$m.lean"; done
