#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node control.js | diff -u <(tail -n +2 REPLAY.log) -
