#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
sha256sum -c LOCAL.sha256 >&2
python3 control.py | diff -u LOCAL.log -
python3 solver-free.py witness-2290.json.gz | diff -u REPLAY-2290.log -
