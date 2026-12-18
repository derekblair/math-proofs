#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
M=${1:-16}; start=${2:-0}; end=${3:-$M}
dir=k12-q0-mod$M
mkdir -p "$dir"
exec 8>"$dir/lock"
flock -n 8 || exit 72
ulimit -v 2500000
for ((i=start;i<end;i++));do
 out="$dir/residue-$i"
 [[ ! -s $out.tsv ]] || continue
 env PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 \
  ./M25SmallCountPacked 6 12 18 "$i" "$M" 1 <tree/case-6-0.base >"$out.part" 2>"$out.stderr"
 grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$out.part")
 mv "$out.part" "$out.tsv"; tail -1 "$out.tsv";tail -1 "$out.stderr"
done
