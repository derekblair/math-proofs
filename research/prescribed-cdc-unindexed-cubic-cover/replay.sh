#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
graph="$(realpath ../prescribed-cdc-finite-tree-frontend)"
cubic="$(realpath ../prescribed-cdc-original-cubic-frontend)"
chart="$(realpath ../prescribed-cdc-cubic-charted-cover)"
w="$(mktemp -d)"; trap 'rm -rf "$w"' EXIT
cp -- *.lean "$base"/{CutSemantics,FluxSemantics,Tripod,ClosureBridge}.lean "$graph"/*.lean "$cubic"/*.lean "$chart"/*.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in CutSemantics FluxSemantics Tripod ClosureBridge TreeOrientation TreeBranching ShapeLeaves FlowOnTree QuotientFlowLift CutOnTree RobustGraphLift PhysicalCutCount SolverLift PhysicalMarkFlux CubicCutLift CubicTreeDecomposition CoverAlgebra FundamentalEven CircuitPrefix GraphCoverLift CircuitRoutingChart TreeEdgeIncidence ChartCoverAssembly CubicChartSolver CircuitIndex ChartFromOrder WalkCycleIndex UnindexedCubicCover; do
    "${LEAN_BIN:-lean}" -o "$m.olean" "$m.lean"
done
