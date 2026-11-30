#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" PairComb.lean
python3 control.py
