#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
{
  echo 'Python stdout:'
  python3 check.py
  echo
  echo 'Lean 4.27.0:'
  lean SparseAudit.lean
} | diff -u CONTROL.log -
echo 'Sparse syndrome exact replay passed'
