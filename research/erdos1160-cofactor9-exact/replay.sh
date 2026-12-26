#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
(
  cd cyclic
  sha256sum -c SOURCE.sha256
  node finite.js
  python3 small.py
  python3 tail.py
  python3 mesh.py
)
(
  cd joint
  sha256sum -c SOURCE.sha256
  python3 small.py
  node exact-finite.js
  node coarse-finite.js
  python3 tail.py
  python3 mesh.py
  python3 cyclic-small-joint.py
)
printf '%s\n' PETER-COFACTOR9-FULL-COLD-REPLAY-PASS
