# Replay
Unpack alongside the original compact s=1 pilot production source so
this folder is named symbolic-size1, beneath the directory containing
project.js, grid-order.js, manifest.js and run.js. Add split-affine.js
from the original F3 audit evidence (a copy is supplied here and can be
copied to the parent folder if absent). Generate the original
MANIFEST.log and four RUN*.log files via the compact old replay. From
the parent folder use:

    TOMAR_FAST_GRIDS=1 node symbolic-size1/audit-partial.js 8
    symbolic-size1/paired.sh
    TOMAR_FAST_GRIDS=1 node symbolic-size1/batch-control.js

The paired run writes raw controls locally, checks identity/status
conservation, and prints whole digests. The frozen artifact omits
those raw manifests and outputs. The pilot and complete-packet sample
are distinct scope descriptions, not additional closure claims.
