#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
{
  sed '/^const ord=tableau/,$d' "${1:-../erdos151-support29-excess6-six9-r2/control.js}"
  grep '^const catalogue=' control.js
  printf '%s\n' 'for(const f of [10,11]) assert.deepEqual(tableau[f],catalogue[f]); console.log("Both literal rows match the surplus-six regeneration in exact order");'
} | node -
