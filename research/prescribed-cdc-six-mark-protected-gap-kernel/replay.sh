#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 producer.py | diff -u PRODUCER.log -
tail -n+2 PRODUCER.log | diff -u RULES.txt -
python3 independent.py | diff -u INDEPENDENT.log -
"${LEAN:-lean}" Transfer.lean | diff -u LEAN.log -
