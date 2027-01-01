#!/usr/bin/env bash
# External calculations only. Use an unused absolute scratch directory.
set -euo pipefail
umask 077
ulimit -c 0
if [[ $# != 2 || $1 != /* || -e $1 || $2 != /* || ! -f $2 ]]; then
    echo 'usage: bash replay107.sh /absolute/new-scratch /absolute/path/to/67.g' >&2
    exit 2
fi
cd "$(dirname "$0")"
checkout=$(realpath ../../..)
scratch=$(realpath -m "$1")
[[ $scratch != "$checkout" && $scratch != "$checkout/"* ]] || exit 2
mkdir "$scratch"
export TMPDIR="$scratch" OMP_NUM_THREADS=1
flags=(-O3 -march=native -Wall -Wextra -Werror)
g++ -std=c++17 "${flags[@]}" -fopenmp restore94.cpp -o "$scratch/restore"
g++ -std=c++17 "${flags[@]}" marks107.cpp -o "$scratch/marks"
g++ -std=c++20 "${flags[@]}" rows107.cpp -o "$scratch/rows"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt few106.cpp -o "$scratch/scan"
python3 -IB outer96.py 18 33 | "$scratch/restore" --cores > "$scratch/1833.cores" 2> "$scratch/cores.log"
cat "$scratch/cores.log"
(cd "$scratch" && sha256sum 1833.cores)
echo 'order edges cores lists minimum-root quadruples t=0 t=1 t=2'
python3 -IB marks107.py "$scratch/1833.cores" | "$scratch/marks" > "$scratch/24" 2> "$scratch/log24"
cat "$scratch/log24"
test ! -s "$scratch/24"
test "$(wc -l < "$scratch/log24")" -eq 8
python3 -IB windows107.py "$scratch/scan" "$2"
python3 -IB rows107.py "$scratch/rows"
