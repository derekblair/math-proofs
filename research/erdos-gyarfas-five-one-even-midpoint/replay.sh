#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
SOURCE_DIR=$PWD
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
cp CONTROL.txt cover4rings_pure.py domains.py support5.cpp stronger_cap.py odd_deficit.py scout3.py quartet.py path_backend.cpp cover4rings_native.py run5.py summarize.py "$D/"
cd "$D"
python3 domains.py > MIDPOINT_CAP.txt
[[ $(wc -l <MIDPOINT_CAP.txt) == 4581 ]]
c++ -O3 -Wall -Wextra -Werror -std=c++20 support5.cpp -o support5
./support5 < MIDPOINT_CAP.txt > SUPPORT.txt
[[ $(wc -l <SUPPORT.txt) == 4384 ]]
python3 stronger_cap.py < SUPPORT.txt > STRONG.txt
[[ $(wc -l <STRONG.txt) == 1469 ]]
c++ -O3 -Wall -Wextra -Werror -std=c++20 -shared -fPIC path_backend.cpp -o path_backend.so
python3 cover4rings_native.py < CONTROL.txt > ctrl-native.log
python3 cover4rings_pure.py < CONTROL.txt > ctrl-pure.log
cmp ctrl-native.log ctrl-pure.log
cmp ctrl-native.log "$SOURCE_DIR/CONTROL_EXPECTED.log"
python3 run5.py "${1:-5}"
python3 summarize.py > actual.log
cmp actual.log "$SOURCE_DIR/EXPECTED.log"
python3 - <<'PY'
from pathlib import Path
t=Path('actual.log').read_text().splitlines()
print(len(t),"exact profiles,",sum(int(x.split()[-1]) for x in t),"states; zero covers.")
PY
