#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
{ python3 cubic_apex.py; python3 finite_prefix_core.py; node control.js; } | diff -u EXPECTED.log -
