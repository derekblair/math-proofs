#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp AdjacentArcs.md verify4.py verify_other.py four_replay.py path_mass_barrier.py independent_four.mjs ADJACENT-SHA256SUMS "$scratch/"
cat four.jsonl.gz.b64.part* | base64 -d | gzip -dc > "$scratch/four.jsonl"
(
  cd "$scratch"
  sha256sum -c ADJACENT-SHA256SUMS
  python3 four_replay.py
  node independent_four.mjs
  python3 path_mass_barrier.py
)
