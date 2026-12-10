#!/bin/sh
set -eu
cd "$(dirname "$0")"
for source in lean/ThresholdCombiner.lean lean/ShadowBound.lean lean/AdaptiveExposure.lean lean/ConfirmedSelective.lean; do
  if [ -n "${LEAN_BIN:-}" ]; then
    "$LEAN_BIN" "$source"
  else
    lake env lean "$source"
  fi
done
python3 checks/threshold.py
python3 checks/shadow.py
python3 checks/exposure.py
python3 checks/confirmed.py
