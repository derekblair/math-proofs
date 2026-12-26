#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
packet=$PWD
input_roster=
if [[ $# -eq 2 && $1 == --ready-roster ]]; then
 input_roster=$(realpath -- "$2")
fi
physical=${PP12_F5_PHYSICAL:-../pp12-k6-five-fixed-physical-normal-form}
physical=$(cd "$physical"; pwd)
jobs=${JOBS:-4}
[[ $jobs =~ ^[1-9][0-9]*$ ]]
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
if [[ $# -eq 2 && $1 == --ready-roster ]]; then
 cp -- "$input_roster" roster.txt
else
 [[ $# -eq 0 ]]
 (cd "$physical"; sha256sum -c SOURCE.sha256)
 python3 "$physical/physical_f5.py" >roster.txt 2>roster.log
 cmp "$physical/PRIMARY.log" roster.log
fi
sha256sum -c "$physical/ROSTER.sha256"
awk '{$2=""; sub(/  /," "); print NR-1,$0}' roster.txt >INPUT
awk '{print NR-1,$1,$2}' roster.txt >LABELS
test "$(wc -l <INPUT)" -eq 156954
split -l 2640 -d INPUT block-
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
sha256sum -c "$packet/EXPECTED.sha256"
python3 "$packet/audit.py" LABELS primary.log alternate.log >RESULT.log
cmp "$packet/RESULT.log" RESULT.log
tail -4 RESULT.log
echo PP12-FIVE-FIXED-ROOTED-REPLAY-PASS
