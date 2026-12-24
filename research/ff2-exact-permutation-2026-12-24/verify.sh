#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
printf '%s  %s\n' ee5d466fec56d51a58710ba9ce6385d77f77df360b3ac6191322c17f345dae6d gp2-ff-exact-ee5d466f.lean | sha256sum -c -
lean +leanprover/lean4:v4.34.1 --stdin -t 0 -DwarningAsError=true < gp2-ff-exact-ee5d466f.lean
