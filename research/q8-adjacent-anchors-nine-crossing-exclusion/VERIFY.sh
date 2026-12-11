#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
sh replay-c9.sh 2>&1 | diff -u replay-c9.log -
