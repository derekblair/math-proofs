#!/usr/bin/env bash
# Run from a clean shell with a private, unused absolute output path.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 1 || $1 != /* || -e $1 ]]; then
    echo 'usage: bash replay113.sh /absolute/new-directory' >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$checks"
export TMPDIR=$scratch OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror -fopenmp -I.)
for file in restore94 cut108 shrink113 quick113; do
    g++ "${flags[@]}" "$file.cpp" -o "$scratch/$file"
done
python3 -IB pack113.py --trace > "$scratch/pack.cpp"
g++ "${flags[@]}" "$scratch/pack.cpp" -o "$scratch/pack"
python3 -IB pocket113.py | cmp - pocket113.log
python3 -IB marks25_113.py | cmp - marks25_113.log
python3 -IB enclosed113.py | cmp - enclosed113.log
python3 -IB envelope113.py
python3 -IB catalog113.py
for i in 30 44; do
    python3 -IB - "$i" <<'PY' | "$scratch/cut108" 2> "$scratch/trace$i"
import sys
sys.path.insert(0,'.')
from quiet111 import emit
emit([(18,30,1)] if sys.argv[1]=='30' else [(20,44,15)])
PY
    if [[ $i == 30 ]]; then
        python3 -IB strike113.py < "$scratch/trace30"
    else
        python3 -IB trace113.py < "$scratch/trace44"
    fi
done
python3 -IB quiet111.py --direct | "$scratch/pack" 2> "$scratch/tracePack"
python3 -IB pack113.py < "$scratch/tracePack"
python3 -IB outer96.py 18 33 | "$scratch/restore94" --cores > "$scratch/18.cores" 2> "$scratch/18.log"
python3 -IB outer96.py 19 40 | "$scratch/restore94" --cores > "$scratch/40.cores" 2> "$scratch/40.log"
python3 -IB cores113.py | "$scratch/restore94" --cores > "$scratch/41.cores" 2> "$scratch/41.log"
python3 -IB batches113.py controls "$scratch/18.cores" > "$scratch/controls"
"$scratch/shrink113" < "$scratch/controls" | tee "$scratch/reference"
"$scratch/quick113" < "$scratch/controls" | cmp - "$scratch/reference"
python3 -IB batches113.py 18 "$scratch/18.cores" | "$scratch/shrink113" > "$scratch/batch18"
for i in 19 20; do
    python3 -IB batches113.py "$i" --parts 8 | "$scratch/shrink113" > "$scratch/batch$i"
done
python3 -IB batches113.py 40 "$scratch/40.cores" --parts 32 | "$scratch/quick113" > "$scratch/batch40"
python3 -IB batches113.py 41 "$scratch/41.cores" --parts 128 | "$scratch/quick113" > "$scratch/batch41"
python3 -IB totals113.py "$scratch"
(cd "$scratch" && sha256sum batch18 batch19 batch40 batch41 batch20)
