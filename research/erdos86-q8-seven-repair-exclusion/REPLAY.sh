#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
node canonical.js | diff -u EXPECTED-CANONICAL.log -
node control.js | diff -u EXPECTED.log -
