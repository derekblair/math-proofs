#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
{
  printf '%s\n' 'import Mathlib.Data.List.SplitBy' 'import Mathlib.Data.Nat.Bitwise' 'import Mathlib.Algebra.BigOperators.Ring.Finset'
  cat "$here/BaseCheck.lean"
  sed '/^import /d' "$here/Geometry.lean"
  cat "$here/GraphCut.lean"
  sed '/^import /d' "$here/PumpCheck.lean"
  cat "$here/LiteralStrip.lean" "$here/DecodeStrip.lean" "$here/OldWord.lean" "$here/OldFrame.lean"
  cat "$here/OrderedBoundary.lean" "$here/ExteriorArray.lean" "$here/ActualOrder.lean" "$here/ActualExterior.lean"
  sed '/^import /d' "$here/Splice.lean"
  cat "$here/BoundarySplice.lean" "$here/JoinedGraph.lean"
  node "$here/replay.js" --pump-lean
  node "$here/replay.js" --base-lean
  cat "$here/AllOrders.lean"
} | "${LEAN:-lean}" --stdin
