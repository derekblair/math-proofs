#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
: "${LEAN:=lean}"
: "${MATHLIB:?supply built Mathlib}"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.lean "$d"
cd "$d"
export LEAN_PATH="$d:$MATHLIB/.lake/build/lib/lean$(find "$MATHLIB/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
for s in ThetaSubstitution S3Theta S3ThetaConnect; do
  "$LEAN" -o "$s.olean" "$s.lean"
done
