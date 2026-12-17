#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
python3 - "$tmp" <<'PY'
import hashlib, sys
from pathlib import Path
def contents(root, paths):
    return b''.join((root / x).read_bytes() for x in paths)
root = Path('..')
prior = contents(root, [
    'eg-opposite-hex-five-facial-rings/OppositeHexFacialRings.lean',
    'eg-opposite-hex-oriented-endpoint/OrientedHexOverlay.lean',
    'eg-opposite-hex-combinatorial-incidence/CombinatorialIncidence.lean',
    'eg-opposite-hex-incidence-cycle/IncidenceCycle.lean',
])
assert hashlib.sha256(prior).hexdigest() == '0c49784e0d48dd8660ed5407f57bce287a7d18d29b04a27ff2af786180d60a73'
head, tail = prior.split(b'\n', 1)
old = root / 'eg-opposite-hex-cell-counts'
raw = (old / 'SideDensityBudget.lean').read_bytes().splitlines(keepends=True)
i = next(i for i, l in enumerate(raw) if not l.startswith(b'import '))
prior = head + b'\n' + b''.join(raw[:i]) + tail + b'\n' + b''.join(raw[i:]) + contents(old, [
    'MatchedCorner.lean', 'SlotDensityCycle.lean', 'DyadicCellCounts.lean',
])
assert hashlib.sha256(prior).hexdigest() == 'b0999b614df4e7e769bfdeca59a6939dbd199f37ab5dc441264cf3722d680c64'
finite = root / 'eg-finite-facial-map-endpoint'
raw = (finite / 'FiniteFaceCounts.lean').read_bytes()
offset = raw.index(b'open scoped')
result = raw[:offset] + prior + b'\n' + raw[offset:] + (finite / 'FiniteFaceMapEndpoint.lean').read_bytes()
assert hashlib.sha256(result).hexdigest() == '586962a6089d0c4f72d1157e2a81aad5a4f5601f07188dbb653738f0ba4e29bc', hashlib.sha256(result).hexdigest()
result += b'\n' + contents(root / 'eg-hex-overlap-girth-six', ('HexPairAtlas.lean','HexPairLift.lean','HexPairNormalize.lean','HexDiskEndpoint.lean'))
assert hashlib.sha256(result).hexdigest() == '948f23a0ee0f2e6ed970f96f218ead37505adcd0a6ffa0a1a437b7f65318ab27', hashlib.sha256(result).hexdigest()
result = (root / 'eg-cubic-boundary-lists' / 'IMPORTS.lean').read_bytes() + result + b'\n' + contents(root / 'eg-cubic-boundary-lists', ["CyclicSlotRotation.lean","WedgeCountAndBijection.lean","CubicWedgeFromGraph.lean","RawFaceWedgeTransfer.lean","NonbacktrackingIncidenceCycle.lean"])
assert hashlib.sha256(result).hexdigest() == '293806d27869ed237c27a85d4ad14a772475db080ac78939110aa7fd79b8c53f', hashlib.sha256(result).hexdigest()
result += b'\n' + contents(root / 'eg-cubic-boundary-lists', ["AlternateHexFromTwoSides.lean","FaceEdgeSlotLists.lean","SelectedEdgeMultiplicity.lean","SimpleHexFromGirth.lean","CubicBoundaryListsEndpoint.lean"])
assert hashlib.sha256(result).hexdigest() == '32f08823d17617246f5a3a6059416f240c633d928b568dae21303885df304ee3', hashlib.sha256(result).hexdigest()
result += b'\n' + contents(Path('.'), ["OrientPentagon.lean","AdjacentPentagonsC8.lean","DirtyPentagonSide.lean"])
assert hashlib.sha256(result).hexdigest() == '9833cad7e8d6fac08102dab55b11f8e3ca91250a99e29754f3ba55c4fc21f682', hashlib.sha256(result).hexdigest()
weighted = (root / 'eg-girth-five-overlap-budget' / 'PentagonSideBudget.lean').read_bytes()
assert hashlib.sha256(weighted).hexdigest() == '5cb62bf88c254f7e5d42a0e0c922cf7d453737ce2baf8089865b59baf79ebc5f'
i = weighted.index(b'open scoped')
result = weighted[:i] + result + weighted[i:] + contents(Path('.'), ["CleanPentagonAtlas.lean","MixedFlowerGate.lean","MixedFlowerNormalize.lean","InitialPentagonLabels.lean","MixedFlowerReorientation.lean","ActualShortMixedRules.lean","FlowerCycleConsumers.lean","CleanPentagonMateIDs.lean","NormalizedFiveHexPetals.lean","WeightedActualSides.lean","CompleteOrderedPentagonFlower.lean"])
assert hashlib.sha256(result).hexdigest() == '8c717554c1be2a8c2b214a0d5279afa5273b330a14ec09fb502c643116c55043', hashlib.sha256(result).hexdigest()
Path(sys.argv[1]).write_bytes(result)
PY
"${LEAN:-lean}" -j1 --stdin < "$tmp"
