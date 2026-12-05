#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp P4Boundary.md verify4.py verify_other.py sparse_replay.py path_boundary.py independent_sparse.mjs P4-SHA256SUMS "$scratch/"
cat sparse.jsonl.gz.b64.part* | base64 -d | gzip -dc > "$scratch/sparse.jsonl"
(
  cd "$scratch"
  sha256sum -c P4-SHA256SUMS
  python3 sparse_replay.py
  node independent_sparse.mjs
  python3 path_boundary.py
)
