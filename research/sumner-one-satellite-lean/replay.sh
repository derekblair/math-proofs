#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d "${TMPDIR:-/tmp}/sumner-satellite-lean.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cp MixedStar.lean OneSatellite.lean Audit.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -o MixedStar.olean MixedStar.lean
lean -o OneSatellite.olean OneSatellite.lean
lean Audit.lean
