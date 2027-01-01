#!/usr/bin/env bash
# External checks only. The optional quick run consumes the eighteen recorded cuts.
set -euo pipefail
umask 077
ulimit -c 0
if [[ ( $# != 1 && $# != 2 ) || $1 != /* || -e $1 || ( $# == 2 && $2 != --quick ) ]]; then
    echo 'usage: bash replay109.sh /absolute/new-scratch [--quick]' >&2
    exit 2
fi
cd "$(dirname "$0")"
checkout=$(realpath ../../..)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
export TMPDIR="$scratch"
python3 -IB pairs109.py
g++ -std=c++17 -O3 -Wall -Wextra -Werror -march=native -fopenmp cut109.cpp -o "$scratch/cut"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}"
python3 -IB cores109.py | "$scratch/cut"
python3 -IB cores109.py --85 | "$scratch/cut" --85
python3 -IB cores109.py --witness
python3 -IB last109.py
python3 -IB linked109.py
python3 -IB elementary109.py
if [[ ${2-} == --quick ]]; then
    python3 -IB pockets109.py
else
    python3 -IBu pockets109.py --full
fi
