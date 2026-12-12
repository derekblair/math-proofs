#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 global-check.py > "$t/global"
cmp "$t/global" GLOBAL.log
python3 checks.py > "$t/owner"
cmp "$t/owner" CHECKS.log
echo K5-UNRESTRICTED-EXPONENT-COLD-PASS
