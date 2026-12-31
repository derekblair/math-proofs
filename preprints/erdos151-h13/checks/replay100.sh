#!/usr/bin/env bash
# Use the numbered streams produced by replay99.sh. No Lean or build tree.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 2 || $1 != /* || ! -d $1 || $2 != /* || -e $2 ]]; then
    echo "usage: replay100.sh /prior/streams /new/private/scratch" >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
prior=$1
mkdir "$2"
cd "$2"
export TMPDIR="$PWD"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}"
(
    cd "$prior"
    sha256sum -c - <<'DIGESTS'
d25b5971c20722c620ec7dae2e94e0fe50815b3a965158aa1916f2ff162ee01e  67.in
c09e8ec91ba5d81c5d5b179129b1bccc619f2b5bf6aec2210471e7f0e3d5540d  67.counts
b1c4865b704ce8ddcf8eb7f7fbb4ac44de757633a1a7a6a88cc86496ececc07a  1940.cores
7be5f1b8a450c2d3237cc20b86b29770baefda8ddf50dfbd1e8eda7f7a478727  67.g
DIGESTS
)
for name in restore94 replay74 pairs100 maps100 decode100; do
    g++ -O3 -std=c++17 -march=native -fopenmp -Wall -Wextra -Werror "$checks/$name.cpp" -o "$name"
done
python3 -IB "$checks/seeds94.py" | cmp - "$prior/67.in"
python3 -IB "$checks/seed100.py"
python3 -IB "$checks/raw100.py"
{ head -37 "$prior/67.in"; printf '25 0 0 0 1\n14 23 -1\n'; } |
    ./restore94 --cores >14.g 2>14.log
python3 -IB - "$checks" <<'PY' >layouts
import sys
sys.path.insert(0, sys.argv[1])
from peel98 import graph
from stream100 import LAYOUTS
for i, j in LAYOUTS.items():
    print(i, *graph(j))
PY
for n in 19 25; do
    ./maps100 "$n" "$prior/67.in" 14.g "$prior/1940.cores" "$prior/67.g" <layouts >"$n.codes"
done
./pairs100 <"$prior/67.g" >pairs.out 2>pairs.log
tail -1 pairs.log
python3 -IB "$checks/guards100.py" "$prior/67.g" pairs.out --full >guards.txt
cmp guards.txt "$checks/guards100.txt"
python3 -IB "$checks/stream100.py" "$PWD" "$prior"
python3 -IB "$checks/decode100.py" "$PWD" "$prior" | ./decode100
python3 -IB "$checks/contact100.py"
python3 -IB "$checks/endpoint100.py"
python3 -IB "$checks/endpoint95cuts.py" "$PWD/replay74" >24.txt
python3 -IB "$checks/triples100.py" 24.txt
python3 -IB "$checks/linked100.py"
python3 -IB "$checks/bounds100.py"
sha256sum 14.g 19.codes 25.codes pairs.out guards.txt 24.txt
