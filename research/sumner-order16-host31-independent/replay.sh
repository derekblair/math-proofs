#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >/dev/null
python3 check_high.py | cmp - TEXT/HIGH-ROW.log
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
for f in DATA/*.b64; do base64 -d "$f"; done > "$W/archive.tar.gz"
printf 'f0b5c2ce2d5498405e134eec1f1aa114489c44907ebf29951726dd3f5ab6dc82  %s\n' "$W/archive.tar.gz" | sha256sum -c -
mkdir "$W/atlas"
tar -xzf "$W/archive.tar.gz" -C "$W/atlas"
cd "$W/atlas"
sha256sum -c SOURCE.sha256
bash replay.sh "$@"
