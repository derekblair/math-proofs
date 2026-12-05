#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
python3 verify.py > "$t/DP.log"; cmp "$t/DP.log" REPLAY.log
python3 direct.py > "$t/DIRECT.log"; cmp "$t/DIRECT.log" DIRECT.log
python3 prefix6.py > "$t/PREFIX6.log"; cmp "$t/PREFIX6.log" PREFIX6.log
cxx=${CXX:-c++}
"$cxx" -O3 -std=c++17 -Wall -Wextra direct6.cpp -o "$t/check6"
"$cxx" -O3 -std=c++17 -Wall -Wextra direct_alt.cpp -o "$t/check-alt"
"$t/check6" 6 11 > "$t/W6.log"; cmp "$t/W6.log" W6.log
"$t/check-alt" > "$t/W6-ALT.log"; cmp "$t/W6-ALT.log" W6-ALT.log
cat "$t/W6-ALT.log"
