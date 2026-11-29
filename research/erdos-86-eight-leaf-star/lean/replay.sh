#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SHA256SUMS
for src in CubeExtension Rigid CubeNorm StarGeneral StarGeneralCount StarEightGraph; do
  bash build.sh -o "$src.olean" "$src.lean"
done
bash build.sh StarNineWitness.lean
bash build.sh StarEightBound.lean
