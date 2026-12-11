#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")" && pwd)
J=${1:?chart}; K=${2:?corrections}; W=${3:?weight}; H=${4:-0}; N=${5:-1}; V=${6:-m31-packed-cache}
case "$V" in m31-packed|m31-packed-cache|m31-right-xor-gate|m31-orbit-mask) ;; *) exit 2;; esac
for i in "$J" "$K" "$W" "$H" "$N";do [[ "$i" =~ ^[0-9]+$ ]] || exit 2;done
if [ "$K" = 9 ];then F="$r/original/rep-11-7-$J.base";else F="$r/k10-12/rep-11-7-$J.base";fi
t=$(mktemp -d)
cleanup(){
 local status=$?
 if ((status!=0));then
  local fail="$r/k10-12/diagnostics/fail-$J-$K-$H-$N-$V"
  mkdir -p "$fail"
  for f in stderr local orbit mean;do
   if [[ -f "$t/$f" ]];then cp "$t/$f" "$fail/$f";fi
  done
  printf '%s\n' "$status" >"$fail/exit_code"
 fi
 rm -rf "$t"
}
trap cleanup EXIT
prefix=(env PHASE_PREFIX=1)
if [[ "$V" = m31-right-xor-gate || "$V" = m31-orbit-mask ]];then prefix+=(RIGHT_START_GATE=1 RIGHT_XOR_GATE=1);fi
if [[ "$V" = m31-orbit-mask ]];then prefix+=(ORBIT_MASKS=1);fi
"${prefix[@]}" "$r/bin/$V" 7 "$K" 12 "$H" "$N" <"$F" 2>"$t/stderr" |
awk -v a="$t/local" '/^terminal /{print >a;next}{print}' | (cat "$F";cat) |
 "$r/bin/orbits12wide" 7 "$W" "$K" 12 11 2>"$t/orbit" |
 W14_TOTAL=12 "$r/bin/mean31-quotient" "$K" "$W" 7 0 1 "$F" >"$t/mean"
grep -Eq '^terminal [0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+$' "$t/local"
grep -Eq '^terminal sym [0-9]+ rows [0-9]+ capacity [0-9]+ orbits [0-9]+$' "$t/orbit"
grep -Eq '^terminal 12 0 rows [0-9]+ tests [0-9]+ live [0-9]+$' "$t/mean"
end="$r/k10-12/results/$J-$K-$H-$N-$V.log"
cat "$t/local" "$t/orbit" "$t/mean" > "$end.inflight"
mv "$end.inflight" "$end"
cat "$end"
