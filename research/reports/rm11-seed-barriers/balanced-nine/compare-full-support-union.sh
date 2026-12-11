#!/usr/bin/env bash
# Experimental coverage control only. Run in continuation workspace.
set -euo pipefail
bin=${1:?experimental binary}; j=${2:?chart}; k=${3:?corrections}
w=${4:?Walsh weight}; n=${5:?residue count}
d=$(mktemp -d)
p="k10-12/rep-11-7-$j.base"
for ((h=0;h<n;h++));do
 for mode in base full; do
  opts=()
  if [[ $mode = full ]];then opts+=(ORBIT_FULL_SUPPORT_EXPERIMENTAL=1);fi
  env "${opts[@]}" PHASE_PREFIX=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 \
       ORBIT_MASKS=1 PHASE_TABLE=1 "$bin" 7 "$k" 12 "$h" "$n" < "$p" \
       2>"$d/$h-$mode.log" | \
       awk '/^pin /' | (cat "$p";cat) | \
       KEY_ONLY=1 bin/orbit-keys 7 "$w" "$k" 12 11 > "$d/$h-$mode.keys"
 done
done
for mode in base full; do
 LC_ALL=C sort -u "$d"/*-"$mode".keys > "$d/$mode.union"
done
cmp "$d/base.union" "$d/full.union"
base_count=$(cat "$d"/*-base.keys | wc -l)
full_count=$(cat "$d"/*-full.keys | wc -l)
unique=$(wc -l < "$d/full.union")
(( full_count == unique ))
printf 'exact union %s, base residue entries %s, full-support residue entries %s\n' "$unique" "$base_count" "$full_count"
sha256sum "$d/base.union" "$d/full.union"
