#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 envelope.py | diff -u ENVELOPE.log -
python3 literals.py | diff -u LITERALS.log -
