#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node chart-low.js | diff -u CENSUS-LOW.log -
node incidence.js CENSUS.log | diff -u INCIDENCE.log -
node hall.js CENSUS-LOW.log | diff -u HALL.log -
