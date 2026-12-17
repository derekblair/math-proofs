#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
cp export4.py proper4_terminal.py support3_independent.py four_mark_16digits.txt "$T/"
CXX="${CXX:-g++}"
"$CXX" -O3 -std=c++20 four_mark_exact.cpp -o "$T/roster"
timeout 75s "$T/roster" "$T/roster.hex" > "$T/roster.log"
grep -x 'EXHAUSTED 2871 full-cut states, 584 color-only canonical states (excludes full profile), 77848125 exact composition checks' "$T/roster.log"
python3 - "$T/roster.hex" > "$T/rebuilt" <<'PY'
import sys
for line in open(sys.argv[1]):
    f,b=line.split(); B=int(b,16)
    print(f,''.join(str((B>>(3*i))&7) for i in range(16)))
PY
cmp "$T/rebuilt" four_mark_16digits.txt
(cd "$T" && python3 export4.py)
"$CXX" -O3 -std=c++20 proper4_terminal.cpp -o "$T/direct"
"$CXX" -O3 -std=c++20 proper4_proj.cpp -o "$T/projected"
for k in 1 2; do
 timeout 75s "$T/direct" "$T/ordinary_small4.txt" "$k" 90000000 > "$T/d$k" 2> "$T/d$k.log"
done
grep -x 'COMPLETE 31 patterns 255018 robust envelopes, 0 ghosts, 8524 pairs' "$T/d1"
grep -x 'COMPLETE 18 patterns 151551670 robust envelopes, 0 ghosts, 163551 pairs' "$T/d2"
for k in 1 2 3; do
 timeout 75s "$T/projected" "$T/ordinary_small4.txt" "$k" 90000000 > "$T/p$k" 2> "$T/p$k.log"
done
grep -x 'COMPLETE 31 patterns 255018 robust envelopes after full-matching screen, 0 ghosts, 11706 pairs' "$T/p1"
grep -x 'COMPLETE 18 patterns 150105058 robust envelopes after full-matching screen, 0 ghosts, 163551 pairs' "$T/p2"
grep -x 'COMPLETE 4 patterns 4904359490 robust envelopes after full-matching screen, 0 ghosts, 4944833 pairs' "$T/p3"
