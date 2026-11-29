#!/bin/sh
set -eu
L=${LEAN_BIN:-lean}
C=${LEANC_BIN:-leanc}
export LEAN_PATH=.${LEAN_PATH:+:$LEAN_PATH}
"$L" -o TerminalSound.olean -c TerminalSound.c TerminalSound.lean
"$L" -o TerminalMain.olean -c TerminalMain.c TerminalMain.lean
"$L" -o TerminalPermutation.olean TerminalPermutation.lean
"$L" -o TerminalTrie.olean -c TerminalTrie.c TerminalTrie.lean
"$L" -o TerminalTrieIntegration.olean TerminalTrieIntegration.lean
"$L" -c TrieMain.c TrieMain.lean
"$C" -O3 TerminalSound.c TerminalMain.c TerminalTrie.c TrieMain.c -o terminal-trie
./terminal-trie "${1:-profiles.txt}" "${2:-0}" "${3:-120}"
