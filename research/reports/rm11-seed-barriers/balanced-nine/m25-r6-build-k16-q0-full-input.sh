#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
B=tree/case-6-0.base; D=k16-q0-full
mkdir -p "$D"
awk '/^pin /{print;n++} END{print "terminal 0 0 0 0 0",n,n}' k16-q0-interior/residue-0.tsv k16-q0-transverse/all.tsv >"$D/residue-0.part"
mv "$D/residue-0.part" "$D/residue-0.tsv"
OPENBLAS_NUM_THREADS=1 python3 audit-k14-residue.py "$B" "$D" 1 0 16 >"$D/direct.part"
mv "$D/direct.part" "$D/direct.log"
{ cat "$B";cat "$D/residue-0.tsv"; } |tree/M25OrbitBudget18 6 82 16 18 8 >"$D/orbit.pins.part" 2>"$D/orbit.log.part"
mv "$D/orbit.pins.part" "$D/orbit.pins"
mv "$D/orbit.log.part" "$D/orbit.log"
./AuditSignedOrbitCoverageLinear16 "$B" k12-q0-mod16/linear-group.txt "$D/orbit.pins" 1687156 0 <"$D/residue-0.tsv" >"$D/coverage-linear.part"
mv "$D/coverage-linear.part" "$D/coverage-linear.log"
