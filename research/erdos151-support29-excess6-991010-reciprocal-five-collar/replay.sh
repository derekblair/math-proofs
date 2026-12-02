#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node collar.js | diff -u COLLAR.log -
node fringe.js | diff -u FRINGE.log -
