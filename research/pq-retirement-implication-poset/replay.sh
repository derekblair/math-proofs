#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
node control.js | diff -u REPLAY.log -
cat REPLAY.log
