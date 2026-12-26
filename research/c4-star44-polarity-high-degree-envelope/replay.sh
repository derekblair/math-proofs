#!/bin/sh
set -eu
cd "$(dirname "$0")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
sha256sum -c SOURCE.sha256
python3 verify.py > "$T/VERIFY"
cmp "$T/VERIFY" VERIFY.log
python3 host-control.py > "$T/HOST"
cmp "$T/HOST" HOST.log
cat "$T/VERIFY" "$T/HOST"
echo POLARITY-HOST51-COLD-PASS
