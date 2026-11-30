#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
prev=../eg-opposite-hex-five-facial-rings/OppositeHexFacialRings.lean
echo "8865e19e5204a0623994e659eb30e7cbfde626923c798aad3db816f12cf35c72  $prev" | sha256sum -c -
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat "$prev" OrientedHexOverlay.lean > "$tmp"
echo "0daef349ba38ff5e6cfabd179190bb61128e9b9415a86415d6939c89207c1704  $tmp" | sha256sum -c -
"${LEAN:-lean}" "$tmp"
