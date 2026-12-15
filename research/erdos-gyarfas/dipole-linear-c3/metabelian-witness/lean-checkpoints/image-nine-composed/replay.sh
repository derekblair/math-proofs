#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
M=$(CDPATH= cd -- "${1:?provide a prepared Mathlib 4.27.0 checkout}" && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
python3 -B "$SRC/render_sample.py" "$T/Sample.lean"
cmp "$T/Sample.lean" "$SRC/Sample.lean"
python3 -B "$SRC/data/render.py" "$T/gen"
cmp "$T/gen/Chart002.lean" "$SRC/deps/Chart002.lean"
cp "$SRC"/deps/*.lean "$SRC"/{AlgebraAdapter,Payload,Compose,SampleSites,SampleImage,SampleTwoForks,SlitChart002Trace,SampleAssembled,SampleConcrete,Controls}.lean "$T"
cd "$M"
export LEAN_PATH="$T${LEAN_PATH:+:$LEAN_PATH}"
export BUILD_ROOT="$T"
lake env bash -euc '
  lean --version
  for f in Core Sound Chart002 IntegerWitnessChecker OddRowArithmetic IntegerWitnessSound \
      AtlasImageChecker TapeBranching SignedSlitRows ActualSlitImage SlitRealizedProfile SlitDagReadout \
      SlitCodeCoordinates AlgebraAdapter Payload Compose Sample SampleSites SampleImage \
      SampleTwoForks SlitChart002Trace SampleAssembled SampleConcrete Controls; do
    printf "CHECK %s\n" "$f"
    lean -j1 --root="$BUILD_ROOT" -o "$BUILD_ROOT/$f.olean" "$BUILD_ROOT/$f.lean"
  done
'
echo PASS
