#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 cap_transfers.py
python3 double_collar_weights.py
