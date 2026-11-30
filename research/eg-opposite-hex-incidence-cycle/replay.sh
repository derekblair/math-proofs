#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
( cd ../eg-opposite-hex-oriented-endpoint; sha256sum -c MANIFEST.sha256 )
( cd ../eg-opposite-hex-combinatorial-incidence; sha256sum -c MANIFEST.sha256 )
prev=../eg-opposite-hex-five-facial-rings/OppositeHexFacialRings.lean
echo "8865e19e5204a0623994e659eb30e7cbfde626923c798aad3db816f12cf35c72 $prev" | sha256sum -c -
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
cat "$prev" ../eg-opposite-hex-oriented-endpoint/OrientedHexOverlay.lean ../eg-opposite-hex-combinatorial-incidence/CombinatorialIncidence.lean IncidenceCycle.lean > "$tmp"
echo "0c49784e0d48dd8660ed5407f57bce287a7d18d29b04a27ff2af786180d60a73 $tmp" | sha256sum -c -
"${LEAN:-lean}" "$tmp"
