#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
proj=$(cd "${1:?Give a Lake project with built pinned Mathlib dependencies}" && pwd)
lean=${LEAN:-lean}
test "$(git -C "$proj/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
"$lean" --version | grep -F 'version 4.34.1'
(cd "$src"; sha256sum -c SOURCE.sha256)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp "$src"/../eg-cubic-face-system-lean/*.lean "$src"/../eg-exposed-boundary-path-grafting-lean/*.lean "$src"/../eg-finite-geometry-reflection-lean/*.lean "$src"/lean/*.lean "$w/"
export LEAN_PATH="$w:$(printf '%s:' "$proj"/.lake/packages/*/.lake/build/lib/lean)"
cd "$w"
for f in TriangleLift TriangleLiftGraph FaceGluing ThreeFaceGluing PolyhedralInterface CubicFaceSystem FacialEdgeGluing ExposedPatch PathAttachment PathPatch ReplayCertificate ExplicitBatch; do
 "$lean" -o "$f.olean" "$f.lean"
done
for i in {00..13}; do
 f=NNBatch$i
 "$lean" -o "$f.olean" "$f.lean"
done
"$lean" -o NNBatchAll.olean NNBatchAll.lean
printf '%s\n' 'import NNBatchAll' '#print axioms TriangleLift.Reflection.Batch.all_covered' '#print axioms TriangleLift.Reflection.Batch.exact_count' > AuditBatch.lean
"$lean" AuditBatch.lean
