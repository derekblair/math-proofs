#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sample=${1:-../tomar-triangle-exterior-exact-cover/SAMPLE.jsonl}
sha256sum -c SOURCE.sha256
python3 catalogue.py recursive | cmp - CATALOGUE.log
python3 catalogue.py independent | cmp - CATALOGUE.log
python3 forced.py "$sample" | cmp - FORCED.log
"${LEAN:-lean}" CliqueRigidity.lean | cmp - LEAN.log
echo 'triangle residual clique rigidity replay passed'
