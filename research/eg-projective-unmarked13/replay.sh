#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
mkdir "$W/extracted"
for f in DATA/*.b64; do base64 -d "$f"; done > "$W/archive.tar.gz"
printf 'ac35e63d75b152c632b3a456282c9ad20a1d5b0c105b1c57a79b22f77c6be284  %s\n' "$W/archive.tar.gz" | sha256sum -c -
tar -xzf "$W/archive.tar.gz" -C "$W/extracted"
cd "$W/extracted"
sha256sum -c MANIFEST.sha256
python3 check-u13.py
