#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$here/../order18" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
sha256sum -c SHA256SUMS
cd "$work"
if [[ -z "${GRAPH20:-}" ]]; then
 "${GENG:-geng}" -cd3D3 20 30 >cubic20.g6
else
 cp -- "$GRAPH20" cubic20.g6
fi
grep -F '  cubic20.g6' "$here/DATA-SHA256SUMS" | sha256sum -c
"${CXX:-g++}" -O3 -std=c++20 "$base/distinct.cpp" -o distinct
./distinct <cubic20.g6
"${CXX:-g++}" -O3 -std=c++20 "$base/search.cpp" -o search
workers=${WORKERS:-8}
[[ $workers =~ ^[1-9][0-9]*$ && $workers -le 128 ]]
split -n "l/$workers" -d -a 3 cubic20.g6 shard-
pids=()
for x in shard-*; do ./search 1000000 <"$x" >"rows-$x" & pids+=("$!"); done
for p in "${pids[@]}"; do wait "$p"; done
cat rows-shard-* >labels20.txt
sha256sum -c "$here/DATA-SHA256SUMS"
python3 "$base/verify.py" cubic20.g6 labels20.txt 510489
