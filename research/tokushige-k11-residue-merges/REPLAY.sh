#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
python3 control.py conditional-shapes.tsv SAFE-NEW.tsv | diff -u EXPECTED.log -
