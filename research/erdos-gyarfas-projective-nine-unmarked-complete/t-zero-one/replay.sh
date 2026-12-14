#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check.py
python3 check-q1.py
python3 check-t0.py
