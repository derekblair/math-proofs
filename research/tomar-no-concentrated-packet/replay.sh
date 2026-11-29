#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node -e 'const raw=console.log;console.log=x=>raw(JSON.stringify(x));require("./packet_gates.js");' | diff -u EXPECTED.json -
