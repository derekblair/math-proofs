#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
parent="$here/../erdos151-support29-quartet-last-three"
scratch="$(mktemp -d)"
trap 'rm -r "$scratch"' EXIT
for name in packet-mate.js CENSUS-LOW.log HALL.log INCIDENCE.log; do
  cp "$parent/$name" "$scratch/"
done
cp "$here/SHAPES-QPATH.json" "$scratch/"
(
  cd "$scratch"
  { STATUS_SET=003300 SKLOG=1 node packet-mate.js && echo "COLD_COMPLETE 003300"; }
) | diff -u "$here/WORD-003300.log" -
