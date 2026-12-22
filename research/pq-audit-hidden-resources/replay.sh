#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
{
  echo 'python3 check.py'
  python3 check.py
  echo
  echo 'Lean 4.27.0 AuditResources.lean (ordinary kernel):'
  lean AuditResources.lean
} | diff -u CONTROL.log -
echo 'Python and Lean exact replay passed'
