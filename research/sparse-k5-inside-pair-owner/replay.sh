#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c UPSTREAM.sha256
{ printf '%s\n' '$ node budget.js'; node budget.js; printf '%s\n' '$ node control.js'; node control.js; } | diff -u REPLAY.log -
python3 rational.py | diff -u RATIONAL.log -
