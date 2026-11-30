#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
"${CXX:-g++}" -O3 -std=c++17 "$here/split.cpp" -o split
"${CXX:-g++}" -O3 -std=c++17 "$here/fast.cpp" -lgmpxx -lgmp -o fast
printf '%s\n' '18154302 366444542' > fixtures39.txt
python3 "$here/audit-dense11.py"
bounds=(0 4000 11000 12000 16000 36000 60000 108000 212473)
for ((i=0; i+1<${#bounds[@]}; ++i)); do
  lo=${bounds[i]}; hi=${bounds[i+1]}
  printf 'started %s\n' "$(date -u +%FT%TZ)" > "status11-$lo.txt"
  ./split 11 18446744073709551615 "$lo" "$hi" 2>"generate11-$lo.txt" |
      ./fast >"unresolved11-$lo.txt" 2>"exact11-$lo.txt"
  printf 'exit 0 at %s\n' "$(date -u +%FT%TZ)" >> "status11-$lo.txt"
done
./split 11 0 2>bins11-summary.txt
python3 "$here/verify-dense11.py"
