#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Modes.lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
for name in asymmetric paired-free one-flex-hard same-one-one; do
  g++ -O3 -std=c++20 "$name.cpp" -o "$work/$name"
  "$work/$name"
done
python3 independent.py
