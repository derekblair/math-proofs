#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
k=$PWD
declare -a jobs=()
for prog in catalogue nearcat singleK4 doubleK4; do
    "${CXX:-g++}" -std=c++20 -O3 -o "$prog" "$prog.cc"
done
./catalogue cat11.txt 13 8 - > skew.log & jobs+=($!)
./catalogue cat12.txt 12 4 - > balanced0.log & jobs+=($!)
./nearcat cat11.txt 12 4 - > balanced2.log & jobs+=($!)
./singleK4 cat10.txt singleK4.jsonl > balancedSingle.log & jobs+=($!)
./doubleK4 doubleK4.jsonl > double.log & jobs+=($!)
node collision26.js & jobs+=($!)
(cd k20k22 && bash replay.sh) & jobs+=($!)
(cd lean && bash replay.sh) & jobs+=($!)
(
  bash lean/build.sh Q9Equality.lean
  bash lean/build.sh ModFour.lean
) & jobs+=($!)
for j in 0 1; do
 (
  bash lean/build.sh -o "OrbitData$j.olean" "OrbitData$j.lean"
  bash lean/build.sh "OrbitCertificate$j.lean"
 ) & jobs+=($!)
done
for pid in "${jobs[@]}"; do wait "$pid"; done
python3 quotient.py
ONLY2=1 node batch.js doubleReps.jsonl > resolved.jsonl
python3 check_counts.py
node periodic/four-translation-witnesses.js
node periodic/near-optimal-profiles.js
