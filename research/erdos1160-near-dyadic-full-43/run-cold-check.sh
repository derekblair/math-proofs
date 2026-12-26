#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
{
 echo '$ python3 six-eight-receiver.py pinned-low/control.py a39/normal-residual.py'
 python3 six-eight-receiver.py pinned-low/control.py a39/normal-residual.py
 printf '\n%s\n' '$ python3 power-audit.py normal-residual.py'
 python3 power-audit.py normal-residual.py
 printf '\n%s\n' '$ python3 power-audit.py s3-residual.py'
 python3 power-audit.py s3-residual.py
} > "$w/current"
python3 receipt-check.py "$w/current" REPLAY.log
cat "$w/current"
