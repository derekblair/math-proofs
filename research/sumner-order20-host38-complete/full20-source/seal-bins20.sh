#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
[[ -s bin/COMPILER.txt ]]
[[ $(find bin -maxdepth 1 -type f | wc -l) -eq 46 ]]
find bin -maxdepth 1 -type f -print0 | sort -z | xargs -0 sha256sum > BINS.sha256
sha256sum --quiet -c BINS.sha256
