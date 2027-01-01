#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
node control.js | diff -u REPLAY.log -
