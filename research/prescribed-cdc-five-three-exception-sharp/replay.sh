#!/bin/sh
set -eu
cd "$(dirname "$0")"
CXX=${CXX:-g++}
L=${LEAN_BIN:-lean}
export LEAN_PATH=.${LEAN_PATH:+:$LEAN_PATH}
"$CXX" -std=c++20 -O3 target_exact.cpp -o exact
./exact 30 3 >EXACT30.fresh.log 2>&1
diff -u EXACT30.log EXACT30.fresh.log
tail -n 2 EXACT30.fresh.log | diff -u WITNESS.txt -
python3 literal.py >LITERAL.fresh.log
diff -u LITERAL.log LITERAL.fresh.log
python3 make_graph_lean.py >LiteralGraph.fresh.lean
diff -u LiteralGraph.lean LiteralGraph.fresh.lean
"$L" -o LiteralThree.olean ./LiteralThree.lean
"$L" -o LiteralGraph.olean ./LiteralGraph.lean
"$L" -o LiteralGraphCuts.olean ./LiteralGraphCuts.lean
