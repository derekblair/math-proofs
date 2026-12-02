#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT HUP INT TERM
python3 stratify_small.py > "$tmp"
diff -u STRATIFIED-SMALL.tsv "$tmp"
timeout 30s python3 control_gamma_dp.py
for f in STRATIFIED-SMALL SHAPES20; do
 timeout 30s python3 bounded_checks.py "$f.tsv"
done
timeout 30s python3 compare_cpp_gamma.py SHAPES20.tsv
