#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node noear-orbit57.js | diff -u NOEAR-ORBIT57.log -
sh replay57-noear.sh
sh replay57-ear.sh
