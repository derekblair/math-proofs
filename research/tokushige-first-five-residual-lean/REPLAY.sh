#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
prefix=TokushigeFiveResidual
got=$(cat "$prefix"Model.lean "$prefix"K[0-5].lean "$prefix"Glue.lean | sha256sum)
test "$got" = "7fc69568cd66e3c5e013c7e346868bdfbb928a4e0acf51ce511c8101bb011e3d  -"
cat "$prefix"Model.lean "$prefix"K[0-5].lean "$prefix"Glue.lean | "${LEAN:-lean}" --stdin
