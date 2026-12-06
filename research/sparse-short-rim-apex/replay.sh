#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
node short-rim-apex-check.js
node short-rim-apex-closure.js P11-INV.log
