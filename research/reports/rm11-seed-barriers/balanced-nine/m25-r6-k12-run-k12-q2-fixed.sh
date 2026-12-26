#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p k12-q2-fixed
exec 7>k12-q2-fixed/lock;flock -n 7 || exit 72
ulimit -v 2500000
unset AUDIT_MOVABLE_POOL
export PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1 CANONICAL_SHEAR=1
export TIMEFORMAT='elapsed %3R user %3U system %3S'
for i in "$@";do
 read -r id x sx y sy orbit < <(awk -v i="$i" '$1==i{print}' k12-q2-zero-pair-atlas.tsv)
 [[ $id == "$i" ]]
 d="k12-q2-fixed/case-$i";mkdir -p "$d";o="$d/residue-0"
 if [[ ! -s $o.tsv ]];then
  mod=1
  if [[ "$i" == 27 || -e "$d/requires-split" ]];then mod=8;fi
  if ((mod==1));then
   if ! { time ./M25K12FixedZeroPair 6 12 18 0 1 1 < <(cat tree/case-6-0.base;printf '\n%s %s %s %s\n' "$x" "$sx" "$y" "$sy") >"$o.part"; } 2>"$o.stderr";then
    if grep -q 'std::bad_alloc' "$o.stderr";then cp "$o.stderr" "$d/unsplit-memory-stop.log";touch "$d/requires-split";mod=8;else cat "$o.stderr" >&2;exit 1;fi
   else
    grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$o.part")
    mv "$o.part" "$o.tsv"
   fi
  fi
  if ((mod>1));then
   paths=()
   for ((j=0;j<mod;j++));do
    b="$d/split-$j-of-$mod"
    if [[ ! -s $b.tsv ]];then
     { time ./M25K12FixedZeroPair 6 12 18 "$j" "$mod" 1 < <(cat tree/case-6-0.base;printf '\n%s %s %s %s\n' "$x" "$sx" "$y" "$sy") >"$b.part"; } 2>"$b.stderr"
     grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$b.part")
     mv "$b.part" "$b.tsv"
    fi
    paths+=("$b.tsv")
   done
   { awk '/^pin /' "${paths[@]}"; awk '/^terminal /{for(i=2;i<=8;i++)t[i]+=$i}END{printf "terminal";for(i=2;i<=8;i++)printf " %.0f",t[i];print ""}' "${paths[@]}"; } >"$o.part"
   mv "$o.part" "$o.tsv";printf 'completed in %s exact residue splits (see split stderr)\n' "$mod" >>"$o.stderr"
  fi
 fi
 if [[ ! -s $d/direct.log ]];then
  OPENBLAS_NUM_THREADS=1 python3 audit-k12-residue.py tree/case-6-0.base "$d" 1 2 >"$d/direct.part";mv "$d/direct.part" "$d/direct.log"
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
 { printf 'fixed signed zero pair %s:%s %s:%s; atlas id %s (%s equivalent)\n' "$x" "$sx" "$y" "$sy" "$i" "$orbit";tail -1 "$o.tsv";tail -1 "$o.stderr";cat "$d/orbit.log";tail -1 "$d/opposite.log"; }|tee "$d/summary"
done
