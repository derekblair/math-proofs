#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node noear-orbit55.js | diff -u NOEAR-ORBIT55.log -
sh replay-low-mid.sh
sh replay-high.sh
sh REPLAY-EAR55.sh
