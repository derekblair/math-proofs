#!/bin/bash
# Discharge hUNSAT: refute the 34 D4T12 CNFs with CaDiCaL (binary LRAT) and check every proof with cake_lpr (CakeML-verified).
# The original LRATs (92 MB) are not committed; ../cnf/LRAT_SHA256.tsv lists their hashes. Fresh proofs may differ byte-wise; only
# the cake_lpr verdict matters. Also confirms the T=11 instance is SAT (non-vacuity). Env: CADICAL (2.1.3 used), CAKE_LPR.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"; O="${OUT:-$(mktemp -d)}"
: "${CADICAL:?path to cadical}"; : "${CAKE_LPR:?path to cake_lpr}"
set +e; "$CADICAL" -q "$here/cnf/D4T11_n8_r5.cnf" >/dev/null; rc=$?; set -e
[ $rc -eq 10 ] || { echo "D4T11: expected SAT (rc 10), got rc=$rc"; exit 1; }; echo "D4T11 SAT (non-vacuity)"
n=0; for cnf in "$here"/cnf/D4T12_*.cnf; do b=$(basename "$cnf" .cnf)
  set +e; "$CADICAL" -q --lrat=true --binary=true "$cnf" "$O/$b.lrat" >/dev/null; rc=$?; set -e
  [ $rc -eq 20 ] || { echo "FAIL $b: cadical rc=$rc"; exit 1; }
  out=$("$CAKE_LPR" "$cnf" "$O/$b.lrat"); [[ "$out" == *"s VERIFIED UNSAT"* ]] || { echo "FAIL $b: $out"; exit 1; }; n=$((n+1)); done
echo "ALL $n/34 s VERIFIED UNSAT (proofs in $O)"
