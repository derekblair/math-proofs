#!/bin/bash
# Discharge hUNSAT for Delta <= 5: for each of the 180 Lean-emitted leaf CNFs (lean/replay.sh with CNF_OUT=<dir>), produce a
# binary LRAT refutation with CaDiCaL and check it with the CakeML-verified cake_lpr.  Usage: recertify.sh <cnf_dir>
# Env: CADICAL (2.1.3 was used), CAKE_LPR. Optional LRAT_XZ_DIR: check the original archived *.lrat.xz proofs (hashes in
# ../manifests/lean_lrat_xz_sha256.txt) instead of regenerating. Fresh proofs may differ byte-wise; only the cake_lpr verdict matters.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"; CNF="${1:?cnf dir}"; W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
: "${CADICAL:=}"; : "${CAKE_LPR:?path to cake_lpr}"
n=0; while read -r h f; do b="${f%.cnf}"; cnf="$CNF/$f"
  echo "$h  $cnf" | sha256sum -c --quiet - || { echo "FAIL $b: CNF hash"; exit 1; }
  if [ -n "${LRAT_XZ_DIR:-}" ]; then xz -dc "$LRAT_XZ_DIR/$b.lrat.xz" > "$W/p.lrat"
  else : "${CADICAL:?path to cadical}"; set +e; "$CADICAL" -q --lrat=true --binary=true "$cnf" "$W/p.lrat" >/dev/null; rc=$?; set -e
       [ $rc -eq 20 ] || { echo "FAIL $b: cadical rc=$rc"; exit 1; }; fi
  out=$("$CAKE_LPR" "$cnf" "$W/p.lrat"); [[ "$out" == *"s VERIFIED UNSAT"* ]] || { echo "FAIL $b: $out"; exit 1; }
  n=$((n+1)); rm -f "$W/p.lrat"
done < "$here/manifests/lean_cnf_sha256.txt"
echo "ALL $n/180 s VERIFIED UNSAT"
