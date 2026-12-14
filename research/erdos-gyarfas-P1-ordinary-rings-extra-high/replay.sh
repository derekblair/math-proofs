#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 selector.py
python3 literal.py
