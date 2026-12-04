#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c HALIN-LEAN.sha256 >&2
cat HalinOpenFringe.lean HalinRemovedEdge.lean.inc | lean --stdin
