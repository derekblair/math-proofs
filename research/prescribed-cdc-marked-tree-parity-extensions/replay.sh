#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${LEAN:-lean}" BudgetExtended.lean | diff -u BudgetLean.log -
python3 GUARD-LITERAL.py | diff -u GUARD-LITERAL.log -
python3 GUARD-WIDE-LITERAL.py | diff -u GUARD-WIDE-LITERAL.log -
echo COMPLETE
