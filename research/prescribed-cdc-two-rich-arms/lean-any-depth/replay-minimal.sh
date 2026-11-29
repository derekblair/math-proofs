#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c FULL.SHA256SUMS
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"${LEAN:-lean}" -o "$T/Induction.olean" Induction.lean
LEAN_PATH="$T${LEAN_PATH:+:$LEAN_PATH}" "${LEAN:-lean}" FullMinima.lean
