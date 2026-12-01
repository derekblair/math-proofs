#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >/dev/null
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
for f in DATA/*.b64; do base64 -d "$f"; done > "$W/archive.tar.gz"
printf '76996f5b83566368f186c6a69ecee5978a3945d2f9b3dfb7a50dcdd546ac5e09  %s\n' "$W/archive.tar.gz" | sha256sum -c -
mkdir "$W/source"
tar -xzf "$W/archive.tar.gz" -C "$W/source"
cd "$W/source"
sha256sum -c SOURCE.sha256
sh replay.sh
