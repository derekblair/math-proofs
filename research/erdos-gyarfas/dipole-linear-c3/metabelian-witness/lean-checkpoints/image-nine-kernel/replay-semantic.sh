#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
mathlib=$(CDPATH= cd -- "${1:?provide a prepared Mathlib v4.27.0 checkout}" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
cp "$root/IntegerWitnessChecker.lean" "$root/OddRowArithmetic.lean" "$root/IntegerWitnessSound.lean" "$build/"
cd "$mathlib"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for f in IntegerWitnessChecker OddRowArithmetic; do
  lake env lean -j1 --root="$build" -o "$build/$f.olean" "$build/$f.lean"
done
lake env lean -j1 --root="$build" "$build/IntegerWitnessSound.lean"
