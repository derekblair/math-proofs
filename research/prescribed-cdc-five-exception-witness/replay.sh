#!/bin/sh
set -eu
cd "$(dirname "$0")"
L=${LEAN_BIN:-lean}
export LEAN_PATH=.${LEAN_PATH:+:$LEAN_PATH}
python3 literal.py >LITERAL.fresh.log
diff -u LITERAL.log LITERAL.fresh.log
python3 make_graph_lean.py >LiteralGraph.fresh.lean
diff -u LiteralGraph.lean LiteralGraph.fresh.lean
"$L" -o LiteralFive.olean ./LiteralFive.lean
"$L" -o LiteralGraph.olean ./LiteralGraph.lean
"$L" -o LiteralGraphCuts.olean ./LiteralGraphCuts.lean
