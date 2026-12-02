#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
parent="$here/../erdos151-support29-quartet-last-three"
python3 "$here/audit.py"
scratch="$(mktemp -d)"
trap 'rm -r "$scratch"' EXIT
for name in packet-mate.js CENSUS-LOW.log HALL.log INCIDENCE.log; do
  cp "$parent/$name" "$scratch/"
done
cp "$here/SHAPES-QPATH.json" "$scratch/"
(
  cd "$scratch"
  { STATUS_SET=033330 SKLOG=1 node packet-mate.js && echo "COLD_COMPLETE 033330"; }
) | diff -u "$here/WORD-033330.log" -
