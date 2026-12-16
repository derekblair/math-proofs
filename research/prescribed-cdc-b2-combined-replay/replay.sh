#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
export CDC_SOURCE=$(cd "$here/../prescribed-cdc-conditioned-192-endpoints" && pwd)
export CDC_EXPORT=$(mktemp -d)
trap 'rm -rf "$CDC_EXPORT"' EXIT
python3 - "$CDC_SOURCE/replay.sh" "$CDC_EXPORT/export-replay.sh" <<'PY'
import sys
from pathlib import Path
source, output = map(Path, sys.argv[1:])
t = source.read_text()
initial = next(l for l in t.splitlines() if l.startswith('D=$(cd'))
assert t.count(initial) == 1
t = t.replace(initial, 'D=$CDC_SOURCE; cd "$D"; sha256sum -c SOURCE.sha256', 1)
assert t.count("echo 'CONDITIONED WIDTH192 ENDPOINT MAJORITY CHECKS COMPLETE'") == 1
t += '\ncp MINIMUM.out "$CDC_EXPORT/MINIMUM.out"\n'
output.write_text(t)
PY
bash "$CDC_EXPORT/export-replay.sh" "$@"
bash "$here/../prescribed-cdc-disjoint-top-endpoints/replay.sh" "$CDC_EXPORT"
bash "$here/../prescribed-cdc-pair-corridor-lift/replay.sh"
echo "COMPLETE CONDITIONAL 192, DISJOINT-ASYMMETRIC, AND PAIR LIFT"
