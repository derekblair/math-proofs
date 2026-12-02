#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?Give a Lake project with built pinned Mathlib dependencies}" && pwd)
dep="$src/../eg-cubic-face-system-lean"
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean=${LEAN:-lean}
"$lean" --version | grep -F 'version 4.34.1'
(cd "$src"; sha256sum -c SOURCE.sha256)
(cd "$dep"; sha256sum -c VERIFIED-SOURCES.sha256)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp "$dep"/*.lean "$src"/*.lean "$w/"
export LEAN_PATH="$w:$(printf '%s:' "$project"/.lake/packages/*/.lake/build/lib/lean)"
cd "$w"
for f in TriangleLift TriangleLiftGraph FaceGluing ThreeFaceGluing PolyhedralInterface CubicFaceSystem FacialEdgeGluing ExposedPatch PathAttachment; do "$lean" -o "$f.olean" "$f.lean"; done
for f in AuditEdge AuditPatch AuditPath; do "$lean" "$f.lean"; done
echo ROOT-EG-EXPOSED-AND-PATH-GRAFT-PASS
