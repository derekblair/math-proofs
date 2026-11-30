#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
base="$(realpath ..)"
dep="$PWD/DEPENDENCIES.txt"; targets="$PWD/TARGETS.txt"
cp -- *.lean "$w/"
cd "$w"
while IFS= read -r p; do
  f="${p##*/}"; cp -- "$base/$p" "$f"
  "${LEAN_BIN:-lean}" -j1 -o "${f%.lean}.olean" "$f"
done <"$dep"
while IFS= read -r m; do
  "${LEAN_BIN:-lean}" -j1 -o "$m.olean" "$m.lean"
done <"$targets"
