#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -I -B orbit.py
python3 -I -B bar.py
