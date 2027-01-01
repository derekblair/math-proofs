#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
node degree-control.js | diff -u DEGREE.log -
node overlap-control.js | diff -u OVERLAP.log -
