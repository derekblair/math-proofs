#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
node independent-negative.js | diff -u INDEPENDENT.log -
node search.js K4 K33 trianglePrism cube fivePrism Petersen ladderP17 | diff -u EXACT.log -
node witness64.js | diff -u WITNESS64.log -
