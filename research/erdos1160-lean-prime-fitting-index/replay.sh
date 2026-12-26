#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for i in CentralFrattini FrattiniRank FixedQuotient FixedQuotientCounting CentralReverse RankedPresentation RankedTypeCount HigmanCocycle HigmanOrbits PrimePowerComparison NilpotentOddComparison FrattiniAutKernel FrattiniGL SolubleFitting OddHallSection SolublePresentation CoprimeFitting PrimeFittingComparison; do
  lean -o "$i.olean" "$i.lean"
done
lean AuditCoprime.lean
lean Audit.lean
