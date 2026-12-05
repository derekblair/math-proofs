#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check-count.py
python3 check-hall.py
node sumner-stable-sector-inventory.js
case "${1:-full}" in
  quick) ;;
  full)
    node sumner-stable-n-minus-ten-replay.js
    node sumner-stable-n-minus-eleven-replay.js
    ;;
  *) echo 'Usage: ./replay.sh [quick|full]' >&2; exit 2 ;;
esac
