#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Fork.lean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
g++ -O3 -std=c++20 report.cpp -o "$work/report"
"$work/report" > "$work/placements"
python3 audit.py "$work/placements"
g++ -O3 -std=c++20 isolation.cpp -o "$work/isol"
"$work/isol"
python3 audit_isolation.py
python3 fixture.py
g++ -O3 -std=c++20 flex-min.cpp -o "$work/fmin"
"$work/fmin"
g++ -O3 -std=c++20 flexplus.cpp -o "$work/fplus"
"$work/fplus"
python3 audit_flexible.py
python3 fixture_flexible.py
