#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum -c SOURCE.sha256
node apex-check.js
node dense-check.js
node closure.js baseline-P11-INV.log
printf '%s\n' TEN-EDGE-APEX-DENSE-COLD-PASS
