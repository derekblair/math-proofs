#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
node covered-arms.js | diff -u REPLAY.log -
