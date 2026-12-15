#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
project="$(cd "$here/../../../lean" && pwd)"
# Share the repository pins with the central verifier.
ELAN_TOOLCHAIN="$(cat "$project/lean-toolchain")"
export ELAN_TOOLCHAIN
expected="$(python3 -c 'import json, sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib"))' "$project/lake-manifest.json")"
mathlib="$(cd "${1:?pass the Mathlib checkout pinned by lean/lake-manifest.json}" && pwd)"
logdir="$(realpath -m "${2:-./wow269-audit}")"
mkdir -p "$logdir"
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
mods=(Wow268 Adjacent KeepTree Core Result Refute269 Small269 Big269 C4_269 Sum269 Answer269)
for m in "${mods[@]}"; do cp "$here/$m.lean" "$build/"; done
cd "$mathlib"
lake env bash -ec '
  set -o pipefail
  d="$1"; logs="$2"; shift 2
  export LEAN_PATH="$d:$LEAN_PATH"
  lean --version | tee "$logs/toolchain.log"
  for m do
    echo "Building $m"
    lean --root="$d" -o "$d/$m.olean" "$d/$m.lean"
  done 2>&1 | tee "$logs/build.log"
  grep -F "depends on axioms:" "$logs/build.log" > "$logs/axioms.log"
  ! grep -Eq "sorryAx|ofReduceBool|Lean.ofReduceBool" "$logs/axioms.log"
  for m do
    leanchecker -v "$m"
    echo "Kernel replay passed: $m"
  done 2>&1 | tee "$logs/replay.log"
' run "$build" "$logdir" "${mods[@]}"
python "$here/Verify269.py" | tee "$logdir/independent.log"
