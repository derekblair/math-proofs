#!/bin/bash
# Replay the committed binary LRAT proofs against all 180 Lean-emitted CNFs.
# Usage: CAKE_LPR=/path/to/verified/cake_lpr recertify.sh <cnf_dir>
# Optional LRAT_XZ_DIR relocates the fresh proof bundle; its hashes must still
# match manifests/fresh_lrat_xz_sha256.txt. CADICAL is no longer needed here.
# Proof generation and solver exit 20 are not independent certification.
set -euo pipefail
fail() { echo "FAIL: $*" >&2; exit 1; }
[[ $# -eq 1 ]] || fail "usage: recertify.sh <cnf_dir>"
here="$(cd "$(dirname "$0")/.." && pwd)"
CNF="$1"
proof_dir="${LRAT_XZ_DIR:-$here/proofs/lrat}"
: "${CAKE_LPR:?path to verified cake_lpr}"
[[ -x "$CAKE_LPR" ]] || fail "CAKE_LPR is not executable: $CAKE_LPR"
W="$(mktemp -d)"
trap 'rm -rf "$W"' EXIT

# Validate the complete set before invoking the checker. Neither a truncated
# manifest nor duplicated entries may turn a partial replay into success.
python3 - "$here" "$CNF" "$proof_dir" "$W/cases.txt" <<'PY'
import hashlib
import re
import sys
from pathlib import Path

here, cnfs, proofs, cases = map(Path, sys.argv[1:])

def manifest(path, suffix):
    entries = {}
    pattern = re.compile(r"([0-9a-f]{64})  ([A-Za-z0-9][A-Za-z0-9_.-]*" + re.escape(suffix) + r")")
    for number, line in enumerate(path.read_text().splitlines(), 1):
        match = pattern.fullmatch(line)
        if match is None:
            raise ValueError(f"{path.name}:{number}: malformed manifest entry")
        digest, name = match.groups()
        if name in entries:
            raise ValueError(f"{path.name}: duplicate entry {name}")
        entries[name] = digest
    if len(entries) != 180:
        raise ValueError(f"{path.name}: expected 180 unique entries, got {len(entries)}")
    return entries

def check_files(directory, entries, suffix):
    actual = {p.name for p in directory.glob('*' + suffix)}
    if actual != set(entries):
        raise ValueError(f"{directory}: file coverage mismatch; missing={sorted(set(entries) - actual)}, extra={sorted(actual - set(entries))}")
    for name, expected in entries.items():
        digest = hashlib.sha256()
        with (directory / name).open('rb') as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                digest.update(chunk)
        if digest.hexdigest() != expected:
            raise ValueError(f"{name}: SHA256 mismatch")

try:
    cnf_entries = manifest(here / 'manifests/lean_cnf_sha256.txt', '.cnf')
    proof_entries = manifest(here / 'manifests/fresh_lrat_xz_sha256.txt', '.lrat.xz')
    if {name[:-4] for name in cnf_entries} != {name[:-8] for name in proof_entries}:
        raise ValueError('CNF and proof manifest coverage differ')
    check_files(cnfs, cnf_entries, '.cnf')
    check_files(proofs, proof_entries, '.lrat.xz')
    cases.write_text(''.join(name + '\n' for name in cnf_entries))
except (OSError, ValueError) as error:
    sys.exit(f'FAIL: {error}')
PY

n=0
while IFS= read -r f; do
  b="${f%.cnf}"
  xz -dc -- "$proof_dir/$b.lrat.xz" > "$W/p.lrat" || fail "$b: invalid xz proof"
  [[ -s "$W/p.lrat" ]] || fail "$b: empty LRAT proof"
  if "$CAKE_LPR" "$CNF/$f" "$W/p.lrat" > "$W/checker.out" 2> "$W/checker.err"; then
    grep -Fxq 's VERIFIED UNSAT' "$W/checker.out" || {
      cat "$W/checker.out" "$W/checker.err" >&2
      fail "$b: checker did not report s VERIFIED UNSAT"
    }
  else
    rc=$?
    cat "$W/checker.out" "$W/checker.err" >&2
    fail "$b: checker exit $rc"
  fi
  n=$((n+1))
done < "$W/cases.txt"
[[ $n -eq 180 ]] || fail "expected 180 verified proofs, got $n"
echo "ALL $n/180 s VERIFIED UNSAT"
