#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/URMCliquePorts.lean" && lake env lean "$dir/URMBridgeVerifier.lean")
for file in port-grammar-replay.py urm-clique-width-replay.py; do
  python3 "$dir/$file"
done
