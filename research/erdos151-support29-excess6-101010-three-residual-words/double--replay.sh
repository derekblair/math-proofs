#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
node chart.js | diff -u CHART.log -
node control.js | diff -u REPLAY.log -
