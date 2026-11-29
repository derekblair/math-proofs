#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
cd "$src"
emit() {
  cat C8MatchingBound.lean
  for m in C8ActualWeightedIncidence C8GenericPorts C8PointwiseChartBounds \
    C8ActualContactMask C8CapContactTypes C8TwoOutsideCycle C8PairContactCut \
    C8ExteriorRowStock C8OppositePairStocks; do
    sed '/^import /d' "$m.lean"
  done
  case "$1" in
    atlas)
      for m in C8ShardedAtlas C8MatchingFourAtlasCore; do sed '/^import /d' "$m.lean"; done
      cat C8MatchingFourAtlasPilot.inc C8MatchingFourAtlasSeed14.inc ;;
    stock)
      for m in C8MaximumMatchingCount C8GraphPairedStocks C8PairedMaskBank C8PairedDomainSplit C8PairedStockGrowth; do
        sed '/^import /d' "$m.lean"
      done
      cat C8MatchingFourStockPilot.inc
      sed '/^import /d' C8SingletonRootClique.lean ;;
    *) return 2 ;;
  esac
}
case "$#" in
  1)
    emit "$1" | "${LEAN:-lean}" --stdin ;;
  2)
    [[ "$2" == --emit ]] || exit 2
    emit "$1" ;;
  *) exit 2 ;;
esac
