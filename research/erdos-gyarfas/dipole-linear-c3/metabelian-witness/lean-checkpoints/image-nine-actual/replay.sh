#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
M=$(CDPATH= cd -- "${1:?provide the built pinned Mathlib checkout}" && pwd)
T=${BUILD_DIR:-$(mktemp -d)}
mkdir -p "$T"
T=$(CDPATH= cd -- "$T" && pwd)
export JOBS=${JOBS:-2}
sha256sum -c --quiet <(sed "s#  #  $SRC/#" "$SRC/SHA256SUMS")
A="$SRC/../image-nine-payload"
C="$SRC/../image-nine-classification"
P="$SRC/../image-nine-composed"
BUILD_DIR="$T/arith" bash "$A/replay-all.sh" "$M"
cp "$C"/atlas/*.lean "$C"/{Classification,CoordinateBridge,ImageRestriction,AtlasAddEquiv}.lean "$T/"
cp "$P"/deps/{ActualSlitImage,SlitRealizedProfile,SlitDagReadout,SlitCodeCoordinates,TapeBranching}.lean "$P/Compose.lean" "$T/"
cp "$SRC"/*.lean "$T/"
mkdir -p "$T/typed"
python3 -B "$SRC/render_trace.py" "$A/data" "$T/typed"
python3 -B "$SRC/render_typed_roster.py" "$A/data" "$T/typed/AtlasRosterGenerated.lean"
(cd "$T/typed"; sha256sum -c --quiet "$SRC/GENERATED-SHA256SUMS")
export LEAN_PATH="$T:$T/arith:$T/arith/obj:$T/typed${LEAN_PATH:+:$LEAN_PATH}"
export BUILD_ROOT="$T"
cd "$M"
lake env bash -euc '
  cd "$BUILD_ROOT"
  lean --version
  for m in Data Orbits Coverage Linear ActionLaws Model Classification CoordinateBridge ImageRestriction AtlasAddEquiv       ActualSlitImage TapeBranching SlitRealizedProfile SlitDagReadout SlitCodeCoordinates Compose       AmbientLeaf CyclicLeaf PairLeaf TypedChart NormalizedAssembly CodedAssembly       SlitModelTrace NineModelParameters AtlasTraceCheck AtlasTypedRoster AtlasCodeActual; do
    lean -j1 -o "$m.olean" "$m.lean"
  done
  printf "%s\n" typed/Trace*.lean | xargs -P "$JOBS" -n 1 bash -ec '"'"'
      f="$1"; p="${f%.lean}"
      lean -j1 -o "$p.olean" "$f" > "$p.log" 2>&1 || { cat "$p.log"; exit 1; }
      grep -Eq "sorryAx|Lean.trustCompiler|Lean.ofReduceBool|^error" "$p.log" && exit 1
      echo "PASS $(basename "$p")"
    '"'"' _
  lean -j1 -s 32768 -o typed/AtlasRosterGenerated.olean typed/AtlasRosterGenerated.lean
  lean -j1 -s 32768 -o AtlasAllActual.olean AtlasAllActual.lean
  lean -j1 -o NegSlit.olean NegSlit.lean
  lean -j1 -s 32768 AtlasImageNineUnequal.lean
'
