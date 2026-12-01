#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -u check_rules.py
python3 -u check_c4.py
