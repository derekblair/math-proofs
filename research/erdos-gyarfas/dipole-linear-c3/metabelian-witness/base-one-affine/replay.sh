#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B verify_tapes.py
python3 -B root_counts.py
PYTHONWARNINGS=ignore python3 -B all_catalog.py
