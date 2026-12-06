#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp *.py *.json *.log "$scratch/"
cd "$scratch"
python3 recoordinate.py SPLIT-PARTNER.json 1 > REROOT.json
python3 joint.py REROOT.json | diff -u JOINT.log -
python3 independent.py REROOT.json | diff -u INDEPENDENT.log -
echo 'Split partner family exact replay passed'
