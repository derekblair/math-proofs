#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
p=$(cd "$src/../eg-projective-56789-all-quota-three/full-quota-three" && pwd)
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
mkdir "$w/out" "$w/lean"
(cd "$src"; sha256sum -c SOURCE.sha256)
(cd "$p"; sha256sum -c MANIFEST.sha256)
cd "$src"
python3 extract.py "$p" "$w/out"
echo "aa10b8f0a87592a85635faa532097cfdefcbf3b4a6e53a3cda69993d6fe14fbc  $w/out/rows.jsonl" | sha256sum -c
python3 independent.py "$w/out/rows.jsonl"
python3 generate.py "$w/out/rows.jsonl" "$w/lean"
for f in "$w"/lean/*.lean; do cmp "lean/$(basename "$f")" "$f"; done
echo ROOT-EG-NN106-DATA-INDEPENDENT-PASS
