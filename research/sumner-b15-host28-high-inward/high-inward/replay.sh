#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
t=$(mktemp -d);trap 'rm -rf "$t"' EXIT
node prior.js > "$t/PRIOR.log";cmp "$t/PRIOR.log" PRIOR.log
node join.js "$t/PRIOR.log" > "$t/JOIN.log";cmp "$t/JOIN.log" JOIN.log
cat "$t/JOIN.log"
