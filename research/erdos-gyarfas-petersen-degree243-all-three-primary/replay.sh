#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 check_cylinder_masks.cc -o "$tmp/check"
python3 verify_embeddings.py
python3 verify_local.py
python3 emit.py | "$tmp/check"
