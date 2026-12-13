#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node noear-orbit59.js | diff -u NOEAR-ORBIT59.log -
sh replay59-noear.sh
sh replay59-ear.sh
