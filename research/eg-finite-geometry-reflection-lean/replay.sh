#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base="$src/../eg-cubic-face-system-lean"
step="$src/../eg-exposed-boundary-path-grafting-lean"
proj=$(cd "${1:?Give a Lake project with built pinned Mathlib packages}" && pwd)
test "$(git -C "$proj/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean=${LEAN:-lean}
"$lean" --version | grep -F 'version 4.34.1'
(cd "$src"; sha256sum -c SOURCE.sha256)
(cd "$base"; sha256sum -c VERIFIED-SOURCES.sha256)
(cd "$step"; sha256sum -c LEAN-SOURCES.sha256)
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
cp "$base"/*.lean "$step"/*.lean "$src"/*.lean "$w/"
export LEAN_PATH="$w:$(printf '%s:' "$proj"/.lake/packages/*/.lake/build/lib/lean)"
cd "$w"
for f in TriangleLift TriangleLiftGraph FaceGluing ThreeFaceGluing PolyhedralInterface CubicFaceSystem FacialEdgeGluing ExposedPatch PathAttachment PathPatch ReplayCertificate Quota3Fixture; do
  "$lean" -o "$f.olean" "$f.lean"
done
"$lean" AuditPathPatch.lean
"$lean" AuditReflection.lean
echo ROOT-EG-QUOTA3-CONCRETE-CERTIFICATE-PASS
