#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$here/..${PYTHONPATH:+:$PYTHONPATH}"
P=$(mktemp -d)
trap 'rm -rf "$P"' EXIT
sha256sum -c GAIN3-EXTENSION.sha256
python3 verify_three.py 3 gain3-specific.min.gz --clauses >"$P/checked" 2>"$P/log"
test "$(wc -l <"$P/checked")" = 16461
grep -F 'gain 3 supports 16461 literal phase rows ' "$P/log"
python3 - "$P/checked" <<'PY'
import gzip, sys
def parse(file, gz=False):
    f=gzip.open(file,'rt') if gz else open(file)
    with f: rows=[tuple(map(int,l.split())) for l in f]
    if not gz:
        assert all(r[0]==3 for r in rows)
        rows=[r[1:] for r in rows]
    assert all(len(r)==9 for r in rows)
    assert len(set(rows))==len(rows)
    return set(rows)
prior=parse("census-triplets.txt.gz",True)
new=parse("gain3-specific.census.gz",True)
cert=parse(sys.argv[1])
assert len(prior)==105950 and len(new)==351034
assert not new & prior
assert cert <= new
PY
if [[ "${1:-}" == --full ]];then
    "${CXX:-g++}" -std=c++20 -O3 -DLAST_GAIN=3 triple_cap.cpp -o "$P/miner"
    gzip -cd gain3-specific.census.gz | "$P/miner" >"$P/full"
    python3 shrink.py "$P/full" | gzip -n -9 >"$P/compact"
    cmp gain3-specific.min.gz "$P/compact"
fi
