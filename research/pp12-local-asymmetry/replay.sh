#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
packet=$PWD
jobs=${JOBS:-4}
[[ $jobs =~ ^[1-9][0-9]*$ ]]
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
python3 "$packet/support_census.py" >SUPPORT-CENSUS.log
sha256sum -c "$packet/SUPPORT.sha256"
head -18 SUPPORT-CENSUS.log | cmp - "$packet/SUPPORT-SUMMARY.log"
python3 "$packet/skeleton_census.py" >SKELETON-CENSUS.log
cmp "$packet/SKELETON-CENSUS.log" SKELETON-CENSUS.log
python3 "$packet/physical_f3.py" >roster.txt 2>PHYSICAL-PRIMARY.log
cmp "$packet/PHYSICAL-PRIMARY.log" PHYSICAL-PRIMARY.log
sha256sum -c "$packet/ROSTER.sha256"
python3 "$packet/physical_f3.py" --alternate roster.txt 2>PHYSICAL-ALTERNATE.log
cmp "$packet/PHYSICAL-ALTERNATE.log" PHYSICAL-ALTERNATE.log
sed '/^total /d' PHYSICAL-PRIMARY.log | cmp - <(sed '/^total /d' PHYSICAL-ALTERNATE.log)
export PYTHONPATH="$packet"
for control in literal double; do
 python3 "$packet/independent/audit_${control}.py" roster.txt PHYSICAL-PRIMARY.log >"$control.log"
 cmp "$packet/independent/${control^^}.log" "$control.log"
done
awk '{$2=""; sub(/  /," "); print NR-1,$0}' roster.txt >INPUT
awk '{print NR-1,$1,$2}' roster.txt >LABELS
test "$(wc -l <INPUT)" -eq 28621
split -l 1500 -d INPUT block-
args=(-std=c++17 -O3)
if [[ $(uname -m) == x86_64 ]] && grep -qiw popcnt /proc/cpuinfo; then args+=(-mpopcnt); fi
for w in primary alternate; do
 "${CXX:-g++}" "${args[@]}" "$packet/$w.cpp" -o "$w"
 mkdir "$w-shards"
 find . -maxdepth 1 -name 'block-[0-9][0-9]' -print0 | sort -z | xargs -0 -P "$jobs" -n 1 bash -c '
   set -eu
   exe="$1"; f="$2"; out="$exe-shards/${f##*/}.log"
   "./$exe" <"$f" >"$out" 2>"$out.profile"
   test "$(wc -l <"$f")" = "$(wc -l <"$out")"
 ' _ "$w"
 cat "$w-shards"/block-*.log >"$w.log"
done
sha256sum -c "$packet/ROOTED.sha256"
python3 "$packet/audit.py" LABELS primary.log alternate.log >RESULT.log
cmp "$packet/RESULT.log" RESULT.log
tail -4 RESULT.log
echo PP12-THREE-FIXED-ROOTED-REPLAY-PASS
