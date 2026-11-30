#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
python3 - "$tmp" <<'PY'
import hashlib,sys
from pathlib import Path
parts=['../eg-opposite-hex-five-facial-rings/OppositeHexFacialRings.lean','../eg-opposite-hex-oriented-endpoint/OrientedHexOverlay.lean','../eg-opposite-hex-combinatorial-incidence/CombinatorialIncidence.lean','../eg-opposite-hex-incidence-cycle/IncidenceCycle.lean']
prior=b''.join(Path(p).read_bytes() for p in parts)
assert hashlib.sha256(prior).hexdigest()=='0c49784e0d48dd8660ed5407f57bce287a7d18d29b04a27ff2af786180d60a73'
spl=prior.split(b'\n',1)
raw=Path('SideDensityBudget.lean').read_bytes().splitlines(keepends=True)
i=0
while raw[i].startswith(b'import '): i+=1
combined=spl[0]+b'\n'+b''.join(raw[:i])+spl[1]+b'\n'+b''.join(raw[i:])+b''.join(Path(p).read_bytes() for p in ('MatchedCorner.lean','SlotDensityCycle.lean','DyadicCellCounts.lean'))
assert hashlib.sha256(combined).hexdigest()=='b0999b614df4e7e769bfdeca59a6939dbd199f37ab5dc441264cf3722d680c64',hashlib.sha256(combined).hexdigest()
Path(sys.argv[1]).write_bytes(combined)
PY
"${LEAN:-lean}" "$tmp"
