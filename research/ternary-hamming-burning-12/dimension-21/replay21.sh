#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"
sha256sum -c DIM21-SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
base64 -d H21-CERT.tsv.gz.b64 | gzip -dc > "$tmp/H21-CERT.tsv"
g++ -std=c++17 -O3 -Wall -Wextra -DDIM=21 prove21selected.cpp -o "$tmp/prove21"
env -u FIRST "$tmp/prove21" H21-LITERAL-PROFILES.txt > "$tmp/H21-LITERAL.log"
diff -u H21-LITERAL.log "$tmp/H21-LITERAL.log"
env -u PARTIAL node verify21.js "$tmp/H21-CERT.tsv" "$tmp/H21-LITERAL.log" | diff -u H21-CHECK.log -
