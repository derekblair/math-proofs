#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
cp "$src"/VI5Balance{Counts,Data,Check}.lean "$temp/"
cd "$temp"
export LEAN_PATH="$temp${LEAN_PATH:+:$LEAN_PATH}"
"${LEAN_BIN:-lean}" -o VI5BalanceCounts.olean VI5BalanceCounts.lean
"${LEAN_BIN:-lean}" -o VI5BalanceData.olean VI5BalanceData.lean
"${LEAN_BIN:-lean}" VI5BalanceCheck.lean
