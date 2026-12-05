#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
{
  python3 linear-fibre-rank.py
  python3 linear-escape-control.py
  python3 composite-jet-replay.py
  CUBEFULL_CERT_READ=WORK-CERT.jsonl.gz python3 dispatch-tape.py
} | diff -u EXPECTED.log -
