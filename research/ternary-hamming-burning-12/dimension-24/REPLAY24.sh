#!/usr/bin/env sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT HUP INT TERM
cd "$here"
sha256sum -c H24-SHA256SUMS
gzip -dc H24-CERT.tsv.gz > "$scratch/H24-CERT.tsv"
(cd "$scratch"; sha256sum -c "$here/H24-TSV-SHA256")
node "$here/replay24.js" "$scratch/H24-CERT.tsv"
