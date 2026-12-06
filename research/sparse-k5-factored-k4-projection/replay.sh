#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
{ printf '%s\n' '$ node control.js'; node control.js; } | diff -u REPLAY.log -
