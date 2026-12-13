#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node control.js | diff -u REPLAY.log -
python3 en.py | diff -u ENUM.log -
python3 windmill.py | diff -u WINDMILL.log -
python3 labels.py | diff -u LABELS.log -
python3 profiles.py | diff -u PROFILES.log -
