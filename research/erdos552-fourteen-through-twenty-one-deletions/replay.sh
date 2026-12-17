#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 envelope.py | diff -u ENVELOPE.log -
python3 caps.py | diff -u CAPS.log -
python3 subplane.py | diff -u SUBPLANE.log -
