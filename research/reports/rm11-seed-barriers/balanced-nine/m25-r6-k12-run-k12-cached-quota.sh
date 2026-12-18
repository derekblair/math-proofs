#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
q=$1;shift
[[ $q == 2 || $q == 3 || $q == 4 || $q == 5 || $q == 6 ]]
root=k12-cache-quota-$q;mkdir -p "$root"
exec 7>"$root/lock";flock -n 7 || exit 72
ulimit -v 2500000
unset AUDIT_MOVABLE_POOL
sha256sum -c k12-phase-table.sha256
export AUDITED_PHASE_TABLE=k12-phase-table.bin
export PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1 CANONICAL_SHEAR=1
export TIMEFORMAT='elapsed %3R user %3U system %3S'
for i in "$@";do
 if [[ $q == 2 ]];then atlas=k12-q2-zero-pair-atlas.tsv;else atlas=k12-q$q-zero-atlas.tsv;fi
 read -ra row < <(awk -v i="$i" '$1==i{print}' "$atlas")
 [[ ${row[0]} == "$i" && ${#row[@]} == "$((2*q+2))" ]]
 fixed=( "${row[@]:1:2*q}" ); orbit=${row[-1]}
 d="$root/case-$i";mkdir -p "$d";o="$d/residue-0"
 if [[ ! -s $o.tsv ]];then
  { time ./M25K12CachedZeros 6 12 18 0 1 1 "$q" < <(cat tree/case-6-0.base;printf '\n%s\n' "${fixed[@]}") >"$o.part"; } 2>"$o.stderr"
  grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$o.part")
  mv "$o.part" "$o.tsv"
 fi
 if [[ ! -s $d/direct.log ]];then
  if grep -q '^pin ' "$o.tsv";then
   OPENBLAS_NUM_THREADS=1 python3 audit-k12-residue.py tree/case-6-0.base "$d" 1 "$q" >"$d/direct.part"
  else
   printf 'residue 0/1 quota %s exact direct pins 0\nquotient-rank-six full frequency checks 0; interior 0 transverse 0\n' "$q" >"$d/direct.part"
  fi
  mv "$d/direct.part" "$d/direct.log"
 fi
 if [[ ! -s $d/orbit.log ]];then
  { cat tree/case-6-0.base;cat "$o.tsv"; } | tree/M25OrbitBudget18 6 82 12 18 8 >"$d/orbit.pins.part" 2>"$d/orbit.log.part"
  mv "$d/orbit.pins.part" "$d/orbit.pins";mv "$d/orbit.log.part" "$d/orbit.log"
 fi
 if [[ ! -s $d/opposite.log ]];then
  W14_TOTAL=18 tree/M25RankFiveOpposite 12 82 6 0 1 tree/case-6-0.base 8 <"$d/orbit.pins" >"$d/opposite.part"
  W14_TOTAL=18 ./TransverseOppositePlain 12 82 6 0 1 tree/case-6-0.base 8 <"$d/orbit.pins" >"$d/opposite-plain.part"
  cmp "$d/opposite.part" "$d/opposite-plain.part"
  grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live [0-9]+' <(tail -1 "$d/opposite.part")
  mv "$d/opposite.part" "$d/opposite.log";mv "$d/opposite-plain.part" "$d/opposite-plain.log"
 fi
 { printf 'fixed signed zero sites %s; atlas id %s (%s equivalent)\n' "${fixed[*]}" "$i" "$orbit";tail -1 "$o.tsv";tail -1 "$o.stderr";cat "$d/orbit.log";tail -1 "$d/opposite.log"; }|tee "$d/summary"
done
sha256sum -c k12-phase-table.sha256
