#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONOPTIMIZE=0
python3 -u independent.py | diff -u INDEPENDENT.log -
python3 -u control_extras.py | diff -u EXTRAS.log -
python3 orbits.py | diff -u ORBITS.log -
