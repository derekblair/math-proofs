#!/usr/bin/env bash
# Keep a sealed quotient pin file, then checkpoint the independent mean tests.
set -euo pipefail
cd "$(dirname "$0")"
J=${1:?chart}; K=${2:?corrections}; W=${3:?weight}; H=${4:-0}; N=${5:-1}
for i in "$J" "$K" "$W" "$H" "$N";do [[ "$i" =~ ^[0-9]+$ ]] || exit 2;done
(( N>=1 && N<=128 && (N & (N-1))==0 && H<N ))
grep -qx "$J $K $W" k10-12/local.jobs
V=${6:-m31-orbit-mask}
case "$V" in m31-orbit-mask|m31-phase-table|m31-right-three-planes) ;; *) exit 2;; esac
block_size=${MEAN_BLOCK_SIZE:-8192}
[[ "$block_size" =~ ^[1-9][0-9]*$ ]]
F="k10-12/rep-11-7-$J.base"
prefix="k10-12/results/$J-$K-$H-$N-$V.log"
root="k10-12/checkpoints/$J-$K-$H-$N-$V"
mkdir -p "$root"
exec 9>"$root/lock"
flock -n 9 || exit 0
if [[ -s "$prefix" ]];then cat "$prefix";exit;fi
if [[ ! -d "$root/sealed" ]];then
 t=$(mktemp -d "$root/stage.XXXXXX")
 trap 'rm -rf "$t"' EXIT
 opt=(env PHASE_PREFIX=1 RIGHT_START_GATE=1 RIGHT_XOR_GATE=1 ORBIT_MASKS=1)
 if [[ "$V" = m31-phase-table || "$V" = m31-right-three-planes ]];then opt+=(PHASE_TABLE=1);fi
 "${opt[@]}" bin/"$V" 7 "$K" 12 "$H" "$N" <"$F" 2>"$t/local.err" |
 awk -v a="$t/local" '/^terminal /{print >a;next}{print}' | (cat "$F";cat) |
   bin/orbits12wide 7 "$W" "$K" 12 11 >"$t/pins" 2>"$t/orbit"
 grep -Eq '^terminal [0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+ [0-9]+$' "$t/local"
 grep -Eq '^terminal sym [0-9]+ rows [0-9]+ capacity [0-9]+ orbits [0-9]+$' "$t/orbit"
 [[ "$(wc -l <"$t/pins")" = "$(awk '/^terminal sym/{print $9}' "$t/orbit")" ]]
 sha256sum "$F" bin/"$V" bin/orbits12wide bin/mean31-quotient >"$t/provenance"
 split -l "$block_size" -a 6 "$t/pins" "$t/block-"
 (cd "$t"; sha256sum local orbit pins provenance block-* 2>/dev/null >hashes) || [[ ! -s "$t/pins" ]]
 mv "$t" "$root/sealed"
 trap - EXIT
fi
(cd "$root/sealed"; sha256sum --check --status hashes)
sha256sum --check --status "$root/sealed/provenance"
shopt -s nullglob
blocks=("$root"/sealed/block-*)
for block in "${blocks[@]}";do
 name=${block##*/}
 out="$root/$name.log"
 if [[ -s "$out" ]];then continue;fi
 W14_TOTAL=12 bin/mean31-quotient "$K" "$W" 7 0 1 "$F" <"$block" >"$out.inflight"
 grep -Eq '^terminal 12 0 rows [0-9]+ tests [0-9]+ live [0-9]+$' "$out.inflight"
 [[ "$(wc -l <"$block")" = "$(tail -1 "$out.inflight" | cut -d' ' -f5)" ]]
 mv "$out.inflight" "$out"
done
python3 - "$root" "$prefix" <<'PY'
from pathlib import Path
import os
import re
import sys
d,p=map(Path,sys.argv[1:])
local=(d/'sealed/local').read_text()
orbit=(d/'sealed/orbit').read_text()
rows0=int(orbit.strip().split()[-1])
rows=tests=live=0
with p.with_suffix('.inflight').open('w') as out:
    out.write(local)
    out.write(orbit)
    for block in sorted((d/'sealed').glob('block-*')):
        data=(d/(block.name+'.log')).read_text().splitlines()
        r,t,l=map(int,re.fullmatch(r'terminal 12 0 rows (\d+) tests (\d+) live (\d+)',data[-1]).groups())
        assert r==sum(1 for _ in block.open()) and t>=l==len(data)-1
        assert all(x.startswith('mean 12 ') for x in data[:-1])
        for x in data[:-1]:print(x,file=out)
        rows+=r;tests+=t;live+=l
    assert rows==rows0
    print(f'terminal 12 0 rows {rows} tests {tests} live {live}',file=out)
os.replace(p.with_suffix('.inflight'),p)
PY
cat "$prefix"
