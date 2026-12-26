#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
node "$here/replay.js"
{ cat "$here/PumpCheck.lean"; node "$here/replay.js" --pump-lean; } | "${LEAN:-lean}" --stdin
{ cat "$here/BaseCheck.lean"; node "$here/replay.js" --base-lean; } | "${LEAN:-lean}" --stdin
"${LEAN:-lean}" "$here/Geometry.lean"
"${LEAN:-lean}" "$here/Splice.lean"
{
  printf '%s\n' 'import Mathlib.Combinatorics.SimpleGraph.Hamiltonian' 'import Mathlib.Data.Nat.Bitwise'
  cat "$here/PumpCheck.lean"
  sed '/^import /d' "$here/Splice.lean"
  cat "$here/LiteralStrip.lean" "$here/BoundarySplice.lean"
} | "${LEAN:-lean}" --stdin
{
  printf '%s\n' 'import Mathlib.Data.List.SplitBy' 'import Mathlib.Data.Nat.Bitwise' 'import Mathlib.Algebra.BigOperators.Ring.Finset'
  cat "$here/BaseCheck.lean"
  sed '/^import /d' "$here/Geometry.lean"
  cat "$here/GraphCut.lean"
  sed '/^import /d' "$here/PumpCheck.lean"
  sed '/^import /d' "$here/Splice.lean"
  cat "$here/LiteralStrip.lean" "$here/DecodeStrip.lean" "$here/OldWord.lean" "$here/OldFrame.lean" "$here/OrderedBoundary.lean" "$here/ExteriorArray.lean" "$here/ActualOrder.lean" "$here/ActualExterior.lean" "$here/BoundarySplice.lean" "$here/JoinedGraph.lean"
} | "${LEAN:-lean}" --stdin
