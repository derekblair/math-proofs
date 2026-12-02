#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
d="$(cd -- "$(dirname -- "$BASH_SOURCE")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
lake env lean --version
for x in ChainPairCatalogue BlockerRank PairWeight; do
  lake env lean --root="$d" -o "$t/$x.olean" "$d/$x.lean"
done
cd "$t"
python3 "$d/types4.py" >types4-counts.txt
python3 - <<'PY'
import json
for ix,E,T in json.load(open('types4.json')):
    if ix!='11':continue
    F=T[0]+T[1]
    with open('input-11.txt','w') as f:
        print(len(F),file=f)
        for p in F:print(len(p),*p,file=f)
PY
g++ -O3 -std=c++17 "$d/local4.cpp" -o local4
g++ -O3 -std=c++17 "$d/two-census.cpp" -o two-census
g++ -O3 -std=c++17 "$d/literal21.cpp" -o literal21
./local4 <input-11.txt >pairs-11.txt 2>local-11.txt
./two-census 11 14 84 emit 0 2>chain-all-census.log | tee chain-all-inputs.txt |
  ./literal21 emit >chain-all-witnesses.txt 2>chain-all-literal.log
python3 "$d/chain-audit.py" >chain-audit.txt
sha256sum -c "$d/chain-sha256.txt"
cat local-11.txt chain-all-census.log chain-all-literal.log chain-audit.txt
