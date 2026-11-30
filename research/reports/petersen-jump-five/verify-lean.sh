#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
node "$here/replay.js"
{ cat "$here/PumpCheck.lean"; node "$here/replay.js" --pump-lean; } | "${LEAN:-lean}" --stdin
{ cat "$here/BaseCheck.lean"; node "$here/replay.js" --base-lean; } | "${LEAN:-lean}" --stdin
"${LEAN:-lean}" "$here/Geometry.lean"
"${LEAN:-lean}" "$here/Splice.lean"
