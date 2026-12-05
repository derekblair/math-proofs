#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 control.py
python3 solver-free.py witness-2281.json.gz
