#!/usr/bin/env bash
# Quick replay uses the stored layouts. Full replay regenerates the 80-edge join.
set -euo pipefail
umask 077
checks=$(cd "$(dirname "$0")" && pwd)
checkout=$(cd "$checks/../../.." && pwd)
cd "$checks"
if [[ $# -ne 1 || ( $1 != --quick && $1 != /* ) ]]; then
    echo 'usage: bash replay110.sh --quick | /absolute/new-scratch' >&2
    exit 2
fi
if [[ $1 != --quick ]]; then
    scratch=$(realpath -m "$1")
    [[ $scratch != "$checkout" && $scratch != "$checkout/"* && ! -e $scratch ]] || exit 2
    mkdir "$scratch"
    export TMPDIR=$scratch
fi
for driver in pockets110 linked110 linkedrows110 linkedgraph110 last109 last110; do
    python3 -IB "$driver.py"
done
python3 -IB sparse110.py --direct
if [[ $1 == --quick ]]; then
    python3 -IB eighty110.py
else
    python3 -IB blank110.py --emit "$scratch/cuts80"
    sha256sum < "$scratch/cuts80"
    python3 -IB eighty110.py "$scratch/cuts80"
fi
