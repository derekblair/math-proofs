#!/bin/bash
# V3 hygiene over all 107 Lean files (105 K4D11 modules and both audits): no sorry / admit / native_decide /
# axiom declarations / unsafe / implemented_by / extern / debug.skipKernelTC; lists every `decide` use for review
# (decide only on concrete Fin data).
set -euo pipefail
HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
exec python3 "$HERE/hygiene.py"
