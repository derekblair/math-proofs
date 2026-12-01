#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
base64 -d control.js.gz.b64 | gzip -dc > "$W/control.js"
printf '1bb7844154aca416fb939da528cf7cb9c8009fd21dcea5ed51ffd41cee5ed9a7  %s\n' "$W/control.js" | sha256sum -c -
node "$W/control.js" | tee "$W/replay.log"
tail -n +2 REPLAY.log | cmp - "$W/replay.log"
