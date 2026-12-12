#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src=$PWD
sha256sum -c SHA256SUMS
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp "$src"/* "$tmp/"
cd "$tmp"
python3 -I - <<'PY'
from pathlib import Path
import base64, gzip
for k in (3, 4, 5, 6):
    parts = sorted(Path().glob(f'result-{k}.jsonl.gz.b64.part*'))
    assert parts
    text = ''.join(p.read_text() for p in parts)
    Path(f'result-{k}.jsonl').write_bytes(gzip.decompress(base64.b64decode(text)))
PY
sha256sum -c RAW_SHA256SUMS
python3 -B verify4.py > verification.actual
python3 -I - <<'ROWS'
import ast
from pathlib import Path
normalized = []
for line in Path("verification.actual").read_text().splitlines():
    prefix, counts = line.split(" {", 1)
    n = ast.literal_eval("{" + counts)
    assert set(n) <= {"dual", "branch"}
    normalized.append(f"{prefix} dual={n.get('dual',0)} branch={n.get('branch',0)}")
assert normalized == Path("verification.log").read_text().splitlines()
ROWS
python3 -B control.py | diff - control.log
python3 -B size2.py | diff - size2.log
if [[ "${RUN_LEAN:-0}" == 1 ]]; then
  "${LEAN:-lean}" -j1 Sig4.lean | diff - lean.log
  if [[ -z "${LEAN_PATH:-}" ]]; then
    M="${MATHLIB_ROOT:?Set MATHLIB_ROOT or LEAN_PATH for the pinned Mathlib}"
    export LEAN_PATH="$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
  fi
  "${LEAN:-lean}" -j1 Sound.lean | diff - sound-lean.log
fi
echo 'Exact certificate replay passed.'
