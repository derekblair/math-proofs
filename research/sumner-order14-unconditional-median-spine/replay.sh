#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
(node -v; node check.js) | cmp REPLAY.log -
"${LEAN:-lean}" MedianBudget.lean
