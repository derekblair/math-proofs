#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" NoContractibleTriangle.lean
