#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for prefix in double pure residual; do
  mkdir "$tmp/$prefix"
  for f in "$base/$prefix"--*; do
    name=${f##*/}
    cp "$f" "$tmp/$prefix/${name#*--}"
  done
  (cd "$tmp/$prefix"; bash replay.sh)
done
