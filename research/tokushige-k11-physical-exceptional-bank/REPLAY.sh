#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
cat part-[1-3].lean | "${LEAN:-lean}" -j 1 -M 3000 --stdin
