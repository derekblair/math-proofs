#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?Give a Lake project with the pinned Mathlib packages already built}" && pwd)
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean=${LEAN:-lean}
"$lean" --version | grep -F 'version 4.34.1'
cd "$src"
sha256sum -c VERIFIED-SOURCES.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ./*.lean "$work/"
export LEAN_PATH="$work:$(printf '%s:' "$project"/.lake/packages/*/.lake/build/lib/lean)"
cd "$work"
for f in TriangleLift TriangleLiftGraph FaceGluing ThreeFaceGluing PolyhedralInterface StarOuter CubicFaceSystem FaceSystemOuter; do
  "$lean" -o "$f.olean" "$f.lean"
done
for f in AuditInterface AuditStarOuter AuditCubic AuditFaceSystemOuter; do "$lean" "$f.lean"; done
echo ROOT-FACE-SYSTEM-FULL-CHAIN-FRESH-PASS
