#!/usr/bin/env bash
# External only. Use the saved 19/40 and 25/67 streams from replay99.
set -euo pipefail
umask 077
ulimit -c 0
if [[ ( $# != 2 && $# != 3 ) || $1 != /* || -e $1 || $2 != /* || ! -f $2/67.g ||
      ( $# == 3 && $3 != --quick ) ]]; then
    echo 'usage: bash replay108.sh /absolute/new-scratch /absolute/prior [--quick]' >&2
    exit 2
fi
cd "$(dirname "$0")"
checkout=$(realpath ../../..)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
export TMPDIR="$scratch"
flags=(-O3 -Wall -Wextra -Werror)
g++ -std=c++20 "${flags[@]}" -mpopcnt rows107.cpp -o "$scratch/rows"
python3 -IB rows107.py "$scratch/rows" > "$scratch/prev"
tail -21 tranche107-external.log | cmp - "$scratch/prev"
g++ -std=c++20 "${flags[@]}" -mpopcnt few106.cpp -o "$scratch/scan"
python3 -IB weakrows108.py "$scratch/rows"
python3 -IB orders108.py --check
python3 -IB partner108.py "$scratch/scan" "$2/67.g"
python3 -IB twins108.py
python3 -IB ring108.py --check
python3 -IB short108.py --check
python3 -IB last108.py
if [[ ${3-} == --quick ]]; then exit 0; fi
g++ -std=c++17 "${flags[@]}" -march=native -fopenmp cut108.cpp -o "$scratch/cut"
python3 -IB cores108.py "$2/1940.cores" |
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-1}" "$scratch/cut" 2> "$scratch/trace" |
    tee "$scratch/counts"
python3 -IB strike108.py "$scratch/counts" < "$scratch/trace"
