#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=k12-gate-controls;mkdir -p "$out"
exec 7>"$out/lock";flock -n 7 || exit 72
ulimit -v 2500000
export PHASE_PREFIX=1 ORBIT_MASKS=1 PHASE_TABLE=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1
if (( $# == 0 ));then set -- 0 1;fi
for q in "$@";do
 d="k12-q$q-pilot/residue-0"
 [[ -s $d.tsv ]] || continue
 f="$out/q$q"
 [[ ! -s $f.compare ]] || continue
 for mode in original packed gates;do
  args=()
  if [[ $mode == original ]];then
   exe=./M25SmallCountPacked
  elif [[ $mode == packed ]];then
   exe=./M25SmallCountExactGates; args+=(PACKED_FULL=1 AUDIT_PACKED_FULL=1)
  else
   exe=./M25SmallCountExactGates;args+=(PACKED_FULL=1 LEFT_XOR_GATE=1 RIGHT_EXACT_QUOTA=1)
  fi
  if [[ ! -s $f.$mode.tsv ]];then
   export TIMEFORMAT='elapsed %3R user %3U system %3S'
   { time env "${args[@]}" "$exe" 6 12 18 0 128 "$((1<<q))" <tree/case-6-0.base >"$f.$mode.part"; } 2>"$f.$mode.stderr"
   grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$f.$mode.part")
   cmp <(head -n -1 "$f.$mode.part") <(head -n -1 "$d.tsv")
   cmp <(tail -1 "$f.$mode.part"|cut -d ' ' -f5-) <(tail -1 "$d.tsv"|cut -d ' ' -f5-)
   mv "$f.$mode.part" "$f.$mode.tsv"
  fi
 done
 { for mode in original packed gates;do echo "$mode";tail -1 "$f.$mode.tsv";cat "$f.$mode.stderr";done; } |tee "$f.compare"
done
