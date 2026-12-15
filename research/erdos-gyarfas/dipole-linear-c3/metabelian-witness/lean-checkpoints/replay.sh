#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
lean=${1:-lean}
case "$lean" in
  /*) ;;
  */*) lean="$(pwd)/$lean" ;;
esac
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
cp "$root"/*.lean "$build/"
cd "$build"
"$lean" -j1 -o TapeBranching.olean TapeBranching.lean
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for f in AffineInit ReachableSquare ThetaSubstitution PointwiseAffine SlitGeometry FullSlits MarkedDyadicLaps DyadicPeriods; do
  "$lean" -j1 -o "$f".olean "$f".lean
done
for f in RowDerivation TapeDemo ImageNineChart AffineNineDemo ReachableSquareTerm ThetaLift FiniteShoreDescent DisplacementHulls TranslationClosure AffineAveraging BaseOneDerivedAction; do
  "$lean" -j1 "$f.lean"
done
