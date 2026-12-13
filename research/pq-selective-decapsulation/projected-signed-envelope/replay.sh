#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
python3 -B projected_envelope.py > "$T/python"
diff -u <(sed -n '2,4p' CONTROL.log) "$T/python"
"${LEAN:-lean}" -j1 ProjectedEnvelope.lean > "$T/lean"
diff -u <(sed -n '8,11p' CONTROL.log) "$T/lean"
cat "$T/python" "$T/lean"
