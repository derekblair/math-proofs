#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for x in eg-projective-four-unmarked-check.js eg-projective-four-unmarked-literal.js eg-marked-order-bound-check.js; do
  node "$x" | diff - "$x.log"
done
