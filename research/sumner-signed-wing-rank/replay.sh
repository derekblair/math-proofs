#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
python3 reduced-control.py | diff -u CONTROL.log -
cat CONTROL.log
