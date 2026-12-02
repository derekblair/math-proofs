#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
echo 'N3 low, first exceptional seat O1'
python n3_o_block.py
echo 'N3 low, first and last exceptional seats nonagons'
python n3_nends_block.py
