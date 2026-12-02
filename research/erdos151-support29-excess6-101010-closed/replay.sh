#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for p in independent-all-high independent-charge independent-d3-5 one-mid independent-dmax one-high full; do
  mkdir "$tmp/$p"
  for f in "$base/$p"--*; do
    name=${f##*/}
    cp "$f" "$tmp/$p/${name#*--}"
  done
  if [ "${1:-}" = audit-only ]; then
    (cd "$tmp/$p"; sha256sum -c SOURCE.sha256)
  elif [ "$p" = full ]; then
    (cd "$tmp/$p"; bash replay-last.sh)
  else
    (cd "$tmp/$p"; bash replay.sh)
  fi
done
