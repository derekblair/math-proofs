#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d "${TMPDIR:-/tmp}/sumner-mixed-lean.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cp MixedStar.lean Verify.lean "$tmp/"
cd "$tmp"
lean --version
lean -o MixedStar.olean MixedStar.lean
LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}" lean Verify.lean
