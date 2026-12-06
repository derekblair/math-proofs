#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
input="${TOMAR_MASTER_SOURCE:-$research/tomar-triangle-zero-orbits/verify.js}"
fixture="${TOMAR_PG_SOURCE:-$research/tomar-triangle-exterior-sample-gates/pg33_fixture.py}"
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256
test "$(git hash-object "$input")" = a8d3567ad08a757a93ba67fa7918a67471c291d0
test "$(git hash-object "$fixture")" = 8b10244130036749d3bdaf055b8c88c77f486f3d
node "$input" --emit-representatives > "$t/MASTER.jsonl"
printf '%s  %s\n' dc9dc9e40a2850462c18e5b0fb16aa8e75902cad54a29e380013f2e5ca4888f9 "$t/MASTER.jsonl" | sha256sum -c -
"${CXX:-c++}" -O3 -std=c++20 profile.cpp -o "$t/profile"
"${CXX:-c++}" -O3 -std=c++20 profile-audit.cpp -o "$t/audit"
"$t/profile" --rows < "$t/MASTER.jsonl" > "$t/PROFILE.rows"
"$t/audit" < "$t/MASTER.jsonl" > "$t/AUDIT.rows"
cmp "$t/PROFILE.rows" "$t/AUDIT.rows"
printf '%s  %s\n' 41b09db5e42244cee85aa004e76cccfb0fb1f3c391617f8a0899a91eb45573f7 "$t/PROFILE.rows" | sha256sum -c -
"$t/profile" < "$t/MASTER.jsonl" | cmp - CENSUS.log
cp "$fixture" "$t/pg33_fixture.py"
cp synchronized.py "$t/synchronized.py"
(
 cd "$t"
 PYTHONDONTWRITEBYTECODE=1 python3 synchronized.py witnesses.json
 python3 "$here/canonical-pg.py" "$t/MASTER.jsonl"
) > "$t/PG.log"
cmp "$t/PG.log" PG.log
cat DATA/witness-*.txt | base64 -d | gzip -dc > "$t/WITNESSES.json"
(cd "$t"; sha256sum -c "$here/WITNESSES.sha256")
cmp "$t/witnesses.json" "$t/WITNESSES.json"
echo 'triangle profile census and coordinate synchronized controls replay passed'
