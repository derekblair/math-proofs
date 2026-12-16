#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
../prescribed-cdc-six-reciprocal-vv/replay.sh "$input"
./one-cross/replay.sh "$input"
./one-v/replay.sh "$input"
