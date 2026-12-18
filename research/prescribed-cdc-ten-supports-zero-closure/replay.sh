#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Arithmetic.lean
sh singleton/replay.sh
