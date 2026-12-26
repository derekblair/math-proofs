#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
node ten-edge-wedge-edge-check.js
node ten-edge-wedge-edge-closure.js P11-INV.log
