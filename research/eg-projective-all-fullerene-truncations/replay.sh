#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
S="$PWD"
UPSTREAM=${1:-}
if [[ -n "$UPSTREAM" ]]; then UPSTREAM=$(realpath "$UPSTREAM"); fi
sha256sum -c SOURCE.sha256 >/dev/null
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
for f in DATA/*.b64; do base64 -d "$f"; done >"$W/archive.tar.gz"
printf '48e9a4f24d98ed3765ba7662066527b436977bf0e5cc65a2c70608a79060c8a3  %s\n' "$W/archive.tar.gz" | sha256sum -c -
mkdir "$W/source"
tar -xzf "$W/archive.tar.gz" -C "$W/source" --strip-components=1
cd "$W/source"
sha256sum -c MANIFEST.sha256
if [[ -n "$UPSTREAM" ]]; then
 bash replay.sh "$UPSTREAM"
else
 python3 check-reduction.py
 python3 audit.py
fi
