#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
for chart do
    [ -s "logs/$chart.ok" ] && continue
    ./factor_search exterior "$chart" >"logs/$chart.log" 2>"logs/$chart.err"
    tail -n1 "logs/$chart.log" >"logs/$chart.ok"
done
