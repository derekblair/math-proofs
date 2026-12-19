#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${LEAN_BIN:-lean}" --stdin <Counts.lean | diff -u LEAN.log -
echo PASS
