#!/bin/sh
set -eu
L=${LEAN_BIN:-lean}
C=${LEANC_BIN:-leanc}
export LEAN_PATH=.${LEAN_PATH:+:$LEAN_PATH}
sha256sum -c PROFILES.sha256
"$L" -o TerminalSound.olean -c TerminalSound.c ./TerminalSound.lean
"$L" -o TerminalMain.olean -c TerminalMain.c ./TerminalMain.lean
"$L" -o TerminalPermutation.olean ./TerminalPermutation.lean
"$L" -o TerminalTrie.olean -c TerminalTrie.c ./TerminalTrie.lean
"$L" -o TerminalTrieIntegration.olean ./TerminalTrieIntegration.lean
"$L" -o LiteralInput.olean ./LiteralInput.lean
"$C" -O3 -shared -fPIC -DLEAN_EXPORTING TerminalSound.c TerminalMain.c TerminalTrie.c -o libTripodTerminalExported.so
"$L" --load-dynlib=./libTripodTerminalExported.so -o TerminalLiteralAll.olean ./TerminalLiteralAll.lean
"$L" -o TerminalGapSemantic.olean ./TerminalGapSemantic.lean
"$L" ./AxiomAudit.lean
