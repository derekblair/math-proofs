#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c HALIN-LEAN.sha256 >&2
cat HalinOpenFringe.lean HalinRemovedEdge.lean.inc labelled-plane-fringe.lean.inc edge-reroot-extraction.lean.inc labelled-any-edge.lean.inc embedding-existence.lean.inc | lean --stdin
