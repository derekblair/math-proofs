#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for d in single-hub two-degree-four mixed-hubs; do
  printf '\n== %s ==\n' "$d"
  bash "$d/replay.sh"
done
