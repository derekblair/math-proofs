#!/usr/bin/env bash
set -euo pipefail
data=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 canon.py "$data" | diff -u COVERAGE.log -
python3 independent.py "$data" | diff -u INDEPENDENT.log -
python3 shell.py "$data" | diff -u SHELL.log -
python3 shell_independent.py "$data" | diff -u SHELL-INDEPENDENT.log -
"${LEAN:-lean}" Relay.lean | diff -u LEAN.log -
