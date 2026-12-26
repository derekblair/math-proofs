#!/bin/bash
set -euo pipefail
shopt -s nullglob
here=$(cd "$(dirname "$0")" && pwd)
if [[ -f "$here/PARTS.sha256" ]]; then
  (cd "$here"; sha256sum -c PARTS.sha256 >/dev/null)
fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
for name in source fresh reused atlas prior; do
  archives=("$here/width23-$name.tar.gz".part-*)
  if [[ ${#archives[@]} -eq 0 ]]; then
    tar xzf "$here/width23-$name.tar.gz"
  else
    want=$(awk -v name="width23-$name.tar.gz" '$2==name {print $1}' "$here/ARCHIVES.sha256")
    [[ $(cat "${archives[@]}" | sha256sum | cut -d" " -f1) == "$want" ]]
    cat "${archives[@]}" | tar xz
  fi
  sha256sum -c "toku64-root/$name.SHA256" >/dev/null
done
cd resumed-toku23-no11
for tool in cover23-final rep-pair-enhanced-supp23; do
  g++ -std=c++20 -O3 -D_GLIBCXX_ASSERTIONS "$tool.cc" -o "$tool"
done
python3 independent-keys23.py
python3 verify-0115.py | cmp - WIDTH23-NO11-FRESH.log
python3 audit-split-reuse23.py | cmp - WIDTH23-NO11-REUSE.log
if [[ ${COLD_PHASE:-1} -eq 1 ]]; then
  mkdir -p .phase
  seq 0 11 | xargs -n1 -P3 bash -c './cover23-final "$0" 1 SELECT23-FINAL.txt > ".phase/$0.log"'
  cat .phase/*.log | cmp - ACCEPTED-PHASE23.log
fi
cat WIDTH23-NO11-FRESH.log WIDTH23-NO11-REUSE.log
