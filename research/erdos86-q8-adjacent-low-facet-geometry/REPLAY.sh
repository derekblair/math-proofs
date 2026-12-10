#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
for k in lowfacet c17 c15; do tar -xzf "$base/q8-adjacent-$k.tar.gz" -C "$w"; done
for s in 'sealed LOW-FACET' 'next17 C17' 'next15 C15'; do
 set -- $s
 cmp "$w/$1/PROOF.md" "$base/$2.md"
 (cd "$w/$1" && sha256sum -c SHA256SUMS)
done
(cd "$w/sealed" && sh replay.sh)
(cd "$w/next17" && python3 control.py | diff -u replay.log -)
(cd "$w/next15" && python3 control.py | diff -u replay.log -)
