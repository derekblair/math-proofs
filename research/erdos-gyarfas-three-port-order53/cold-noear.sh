#!/bin/sh
set -eu
cd "$(dirname "$0")"
node suffix53-noear-high.js 0 | diff -u NOEAR-ORBIT.log -
python3 noear-audit.py | diff -u NOEAR-AUDIT.log -
python3 noear-audit.py --argv | xargs -P4 -L1 sh -ec 'node "$@" >/dev/null' sh
