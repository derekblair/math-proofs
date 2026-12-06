#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "$0")"
packet=$PWD
siblings=${PP12_F7_SIBLINGS:-$(dirname "$packet")}
[[ $# -le 1 && (${1:-} == "" || ${1:-} == --join-only) ]]
sha256sum -c SOURCE.sha256
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
masks=(13571 14467 6801 6324)
for i in "${masks[@]}"; do
  cat "DATA/$i-"*.txt | base64 -d >"$work/PP12-F7-Distinct-C6C6-$i.tar.gz"
done
(cd "$work"; sha256sum -c "$packet/ARCHIVES.sha256")
for i in "${masks[@]}"; do
  mkdir "$work/$i"
  tar -xzf "$work/PP12-F7-Distinct-C6C6-$i.tar.gz" -C "$work/$i" --no-same-owner --no-same-permissions
  (cd "$work/$i"; sha256sum -c SOURCE.sha256)
done
stem="$siblings/pp12-k6-seven-fixed"
e="$stem-equal-six-cycle"
d="$stem-distinct-two-triangle-supports"
m4="$stem-mixed-4-shared"
m2="$stem-mixed-two-shared"
m0="$stem-mixed-disjoint"
f="$stem-distinct-c6c6-first-three"
n="$stem-distinct-c6c6-next-two"
if [[ ${1:-} != --join-only ]]; then
  for p in "$e" "$d" "$m4" "$m2" "$m0" "$f" "$n"; do (cd "$p"; bash replay.sh); done
  for i in "${masks[@]}"; do (cd "$work/$i"; bash replay.sh); done
fi
python3 join-f7.py "$e/SUPPORTS.log" "$f/NINE.log" \
  "1880:1880:$e" "5905:6354:$d" "1880:5905:$m4" "1880:6354:$m2" "1880:28707:$m0" \
  "1880:1940:$f/1940" "1880:2956:$f/2956" "1880:4920:$f/4920" \
  "1880:6921:$n/6921" "1880:5010:$n/5010" \
  "1880:13571:$work/13571/13571" "1880:14467:$work/14467/14467" \
  "1880:6801:$work/6801/6801" "1880:6324:$work/6324/6324" >"$work/FULL-F7.log"
cmp FULL-F7.log "$work/FULL-F7.log"
cat "$work/FULL-F7.log"
if [[ ${1:-} == --join-only ]]; then
  echo PP12-F7-RECEIPT-JOIN-PASS
else
  echo PP12-F7-FULL-REPLAY-PASS
fi
