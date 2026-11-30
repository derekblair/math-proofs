#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
base=$(pwd); d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 support_census.py >"$d/support"
cmp SUPPORT-CENSUS.log "$d/support"
python3 skeleton_census.py >"$d/skeleton"
cmp SKELETON-CENSUS.log "$d/skeleton"
python3 kernels.py >"$d/kernels"
cmp KERNELS.log "$d/kernels"
python3 stress.py >"$d/stress"
cmp STRESS.log "$d/stress"
python3 physical_f5.py >"$d/roster.txt" 2>"$d/primary"
cmp PRIMARY.log "$d/primary"
(cd "$d";sha256sum -c "$base/ROSTER.sha256")
python3 physical_f5.py --alternate "$d/roster.txt" 2>"$d/alternate"
cmp INDEPENDENT.log "$d/alternate"
sed '/^total /d' "$d/primary" >"$d/hist"
sed '/^total /d' "$d/alternate" | cmp - "$d/hist"
python3 literal.py "$d/roster.txt" >"$d/literal"
cmp LITERAL.log "$d/literal"
echo PP12-F5-PHYSICAL-NORMAL-FORM-FULL-COLD-PASS
