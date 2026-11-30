#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
if (( $# )); then cat "$1" > "$T/four"; else
  cat "${RESEARCH_ROOT:-..}"/prescribed-cdc-four-circuit/states-* > "$T/four"
fi
python3 four_projection.py "$T/four"
python3 independent.py
"${LE:-lean}" Tokens.lean
"${LE:-lean}" FourGroups.lean
