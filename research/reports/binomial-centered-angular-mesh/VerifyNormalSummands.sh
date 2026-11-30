#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
base="${BINOMIAL_TILT_SOURCE:-../binomial-angular-kl-half-power/BinomialTilt.lean}"
python3 - "$base" <<'PY' | "$@"
import sys
from pathlib import Path

base = Path(sys.argv[1]).read_text()
finite = Path("FiniteBlockLean.lean").read_text()
transfer = Path("PoissonTransferLean.lean").read_text()
curvature = Path("NormalCurvature.lean").read_text().removeprefix("import Mathlib\n")
local = Path("NormalSummandsLean.lean").read_text()

self_mode = finite[finite.index("noncomputable def selfMode "):finite.index("private theorem selfMode_nonneg")]
pois_start = transfer.index("noncomputable def poissonMode ")
poisson = transfer[pois_start:transfer.index("\nend AgrawalIV1", pois_start)]
sys.stdout.write(base + "\nnamespace AgrawalIV1\nopen Real Stirling\n" +
                 self_mode + poisson + "\nend AgrawalIV1\n" + curvature + "\n" + local)
PY
