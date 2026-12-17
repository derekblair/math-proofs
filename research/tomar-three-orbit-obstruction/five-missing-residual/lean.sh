#!/usr/bin/env bash
set -euo pipefail
# Run from a Mathlib checkout or configure LEAN_PATH for its dependencies.
if [[ -n "${LEAN_PATH:-}" ]]; then exec "${LEAN:-lean}" "$@"; fi
exec lake env "${LEAN:-lean}" "$@"
