#!/usr/bin/env bash
set -euo pipefail
if [[ -n "${LEAN_PATH:-}" ]]; then exec "${LEAN:-lean}" "$@"; fi
exec lake env "${LEAN:-lean}" "$@"
