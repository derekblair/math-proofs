#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.lean "$out"
cd "$out"
python3 vi5_one_anchor_classifier_independent.py
python3 vi5_one_anchor_balance_replay.py
python3 vi5_lean_certificate_export.py regenerated.lean
cmp regenerated.lean VI5BalanceData.lean
