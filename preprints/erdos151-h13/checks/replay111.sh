#!/usr/bin/env bash
# External checks only. Use a fresh private directory for the binaries.
set -euo pipefail
umask 077
ulimit -c 0
if [[ ( $# != 1 && $# != 2 ) || ( $# == 2 && $2 != --quick ) || $1 != /* || -e $1 ]]; then
    echo 'usage: bash replay111.sh /absolute/new-scratch [--quick]' >&2
    exit 2
fi
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
cd "$checks"
export TMPDIR=$scratch
for check in blank111 four111 separation111 tie111; do
    python3 -IB "$check.py"
done
python3 -IB quiet111.py | sha256sum
flags=(-std=c++17 -O3 -march=native -Wall -Wextra -Werror)
g++ "${flags[@]}" -fopenmp quiet111.cpp -o "$scratch/quiet"
if [[ ${2-} != --quick ]]; then
    g++ "${flags[@]}" direct111.cpp -o "$scratch/direct"
    python3 -IB quiet111.py --direct | "$scratch/direct"
fi
python3 -IB quiet111.py "${@:2}" | OMP_NUM_THREADS=${OMP_NUM_THREADS:-3} "$scratch/quiet"
