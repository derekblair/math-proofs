#!/usr/bin/env bash
# External checks. Offset j selects lines j+1, j+257, ... of the 18/33 stream.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# -lt 1 || $1 != /* || -e $1 ]]; then
    echo 'usage: bash replay112.sh /absolute/new-directory [offset ...]' >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
shift
cd "$checks"
export TMPDIR=$scratch OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}
for check in linkedgraph110 separation111 prices112; do
    python3 -IB "$check.py"
done
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror -fopenmp)
g++ "${flags[@]}" restore94.cpp -o "$scratch/restore"
python3 -IB outer96.py 18 33 | "$scratch/restore" --cores > "$scratch/cores" 2> "$scratch/restore.log"
(
    cd "$scratch"
    echo 'd5af992819fa7122e23a9b7e5017682210dbd91dabc4191cd4adbc247436f799  cores' | sha256sum -c -
    sha256sum cores
)
python3 -IB - "$scratch" "$@" <<'PY'
from pathlib import Path
import sys
base = Path(sys.argv[1])
cores = (base/'cores').read_text().splitlines()
assert len(cores) == len(set(cores)) == 8652
offsets = list(map(int, sys.argv[2:])) or [0, 64, 128, 192]
assert len(offsets) == len(set(offsets)) and all(0 <= i < 256 for i in offsets)
for k, step in [(1, 0), (len(offsets), 1)]:
    with (base/f'input{step}').open('x') as batch:
        for i in offsets[:k]:
            rows = cores[i::256]
            print(18, 33, len(rows), file=batch)
            print(*rows, sep='\n', file=batch)
print('offsets', *offsets)
PY
g++ "${flags[@]}" quiet111.cpp -o "$scratch/forward"
"$scratch/forward" < "$scratch/input1" | tee "$scratch/forward.log"
python3 -IB reverse112.py "$scratch"
g++ "${flags[@]}" "$scratch/reverse112.cpp" -o "$scratch/reverse"
"$scratch/reverse" < "$scratch/input0" > "$scratch/reverse.log"
head -n 2 "$scratch/forward.log" | cmp - "$scratch/reverse.log"
echo 'reversed first batch agrees'
