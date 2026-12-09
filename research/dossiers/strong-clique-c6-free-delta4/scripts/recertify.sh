#!/bin/bash
# Independently check the committed binary LRAT bundle, then confirm T=11 is SAT.
# Hashes establish input identity only; cake_lpr must accept every proof.
# Env: CADICAL (2.1.2 used for this bundle), CAKE_LPR (independent checker).
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
fail() { echo "FAIL: $*" >&2; exit 1; }

shopt -s nullglob
cnfs=("$here"/cnf/D4T12_*.cnf)
proofs=("$here"/lrat/D4T12_*.lrat)
[[ ${#cnfs[@]} -eq 34 ]] || fail "expected 34 D4T12 CNFs, found ${#cnfs[@]}"
[[ ${#proofs[@]} -eq 34 ]] || fail "expected 34 LRAT proofs, found ${#proofs[@]}"

# Validate the complete manifest before running either tool. Unique case names
# plus the exact file counts ensure that no CNF/proof is silently skipped.
declare -A seen=()
cases=()
while IFS=$'\t' read -r b cnf_sha lrat_bytes lrat_sha checker_status; do
  [[ "$b" == \#* ]] && continue
  [[ "$b" =~ ^D4T12_n[0-9]+_r[0-9]+$ ]] || fail "invalid manifest case: $b"
  [[ -z "${seen[$b]+present}" ]] || fail "duplicate manifest case: $b"
  [[ "$cnf_sha" =~ ^[0-9a-f]{64}$ && "$lrat_sha" =~ ^[0-9a-f]{64}$ ]] || fail "invalid digest for $b"
  [[ "$lrat_bytes" =~ ^[1-9][0-9]*$ ]] || fail "invalid proof size for $b"
  cnf="$here/cnf/$b.cnf"
  proof="$here/lrat/$b.lrat"
  [[ -f "$cnf" && -f "$proof" ]] || fail "missing CNF or proof for $b"
  actual=$(sha256sum -- "$cnf")
  [[ "${actual%% *}" == "$cnf_sha" ]] || fail "CNF hash mismatch for $b"
  actual=$(sha256sum -- "$proof")
  [[ "${actual%% *}" == "$lrat_sha" ]] || fail "LRAT hash mismatch for $b"
  [[ "$(wc -c < "$proof")" -eq "$lrat_bytes" ]] || fail "LRAT size mismatch for $b"
  seen[$b]=1
  cases+=("$b")
done < "$here/cnf/LRAT_SHA256.tsv"
[[ ${#cases[@]} -eq 34 ]] || fail "expected 34 manifest cases, found ${#cases[@]}"
# Pin the same Lean-emitted SAT control used when generating this bundle.
actual=$(sha256sum -- "$here/cnf/D4T11_n8_r5.cnf")
[[ "${actual%% *}" == d421ba404788e24e1e82c91c6257586f902e8e7655333f62c37365e4d2662307 ]] || fail "D4T11 control hash mismatch"
echo "Bundle integrity: 34/34 CNF/proof pairs match the manifest (not certification)"

: "${CADICAL:?path to cadical}"
: "${CAKE_LPR:?path to cake_lpr; independent LRAT certification is required}"
n=0
for b in "${cases[@]}"; do
  if out=$("$CAKE_LPR" "$here/cnf/$b.cnf" "$here/lrat/$b.lrat"); then
    grep -Fxq 's VERIFIED UNSAT' <<< "$out" || fail "$b: checker did not report s VERIFIED UNSAT: $out"
  else
    rc=$?
    fail "$b: checker exited $rc: $out"
  fi
  n=$((n+1))
done
[[ $n -eq 34 ]] || fail "expected 34 independently verified cases, got $n"

if "$CADICAL" -q "$here/cnf/D4T11_n8_r5.cnf" >/dev/null; then
  rc=0
else
  rc=$?
fi
[[ $rc -eq 10 ]] || fail "D4T11: expected SAT (rc 10), got rc=$rc"
echo "D4T11 SAT (non-vacuity)"
echo "ALL $n/34 s VERIFIED UNSAT (committed proofs in $here/lrat)"
