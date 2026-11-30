#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS
node master.js > MASTER.log
TOMAR_FAST_GRIDS=1 node manifest.js 4096 > MANIFEST.log
node verify-chart.js > CHART.log
workers="${TOMAR_WORKERS:-2}"
[[ "$workers" = 1 || "$workers" = 2 || "$workers" = 4 ]]
pids=()
for i in 0 1 2 3; do
  TOMAR_FAST_GRIDS=1 TOMAR_FAST_LITERAL=1 node run.js "$i" 4 > "RUN$i.log" 2> "FRESH-$i.time" &
  pids+=("$!")
  if (( ${#pids[@]} == workers || i == 3 )); then
    for p in "${pids[@]}"; do wait "$p"; done
    pids=()
  fi
done
python3 summarize.py > SUMMARY.log
sha256sum -c PILOT-SHA256SUMS
