#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$p"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
for s in Joint Bridge; do
 base64 -d "$s.tar.gz.b64" > "$d/$s.tar.gz"
 case "$s" in
 Joint) h=7f47b4b00457a0cca6a1d9e7f5735a4e64613392ea668615c112d160d4fe16f1;;
 Bridge) h=820b48f753f46120c70437b09f08917349d0127d0bb60a096aa9ab8ef3863884;;
 esac
 printf '%s  %s\n' "$h" "$d/$s.tar.gz" | sha256sum -c -
 tar -xzf "$d/$s.tar.gz" -C "$d"
 t="$d/Peter-EG-Inner-Hex-$s"
 cmp "$s.md" "$t/PROOF.md"
 (cd "$t"; sha256sum -c SHA256SUMS; bash check.sh)
done
