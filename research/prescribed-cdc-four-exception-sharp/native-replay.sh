#!/bin/sh
set -eu
cd "$(dirname "$0")"
CXX=${CXX:-g++}
L=${LEAN_BIN:-lean}
export LEAN_PATH=.${LEAN_PATH:+:$LEAN_PATH}
"$CXX" -std=c++20 -O3 four_witness.cpp -o four_witness
./four_witness <four_mark_16digits.txt >CENSUS.fresh.log
diff -u CENSUS.log CENSUS.fresh.log
python3 literal.py >LITERAL.fresh.log
diff -u LITERAL.log LITERAL.fresh.log
python3 make_graph_lean.py >LiteralGraph.fresh.lean
diff -u LiteralGraph.lean LiteralGraph.fresh.lean
"$L" -o LiteralFour.olean ./LiteralFour.lean
"$L" -o LiteralGraph.olean ./LiteralGraph.lean
"$L" -o LiteralGraphCuts.olean ./LiteralGraphCuts.lean
C=${LEANC_BIN:-leanc}
"$L" -o FourTable.olean -c FourTable.c ./FourTable.lean
"$C" -O3 -shared -fPIC -DLEAN_EXPORTING FourTable.c -o libFourTable.so
"$L" --load-dynlib=./libFourTable.so -o FourTableLiteral.olean ./FourTableLiteral.lean
