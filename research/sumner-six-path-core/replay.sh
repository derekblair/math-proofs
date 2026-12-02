#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
f=$(mktemp)
trap 'rm -f "$f"' EXIT HUP INT TERM
node control.js > "$f"
python3 census.py < "$f"
node terminal.js "$f"
node all_orders.js "$f"
