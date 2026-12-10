#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
for j in *.js; do node "$j" | diff -u "${j%.js}.log" -; done
