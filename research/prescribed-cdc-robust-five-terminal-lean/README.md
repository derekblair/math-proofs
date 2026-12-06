# Five-mark terminal census slice

The slice checks relaxed cut-envelope compatibility and flux disjointness. It checks only the size-and-richness gap, not exactly nine representatives, profile closure, or the graph reduction.

Compile export.cpp (unchanged paircheck saturation with terminal pass replaced by text serialization) under C++20. Run ./export states.txt profiles.txt. Each of the 51,807 rows has 4 low-first hexadecimal 64-bit flux words and 16 hexadecimal clipped cut codes. The exporter is not used for terminal decisions; closure of this input is an independent prerequisite. Row order and uniqueness are not assumed.

Run sh replay-trie.sh profiles.txt 0 120 with Lean 4.27; LEAN_BIN and LEANC_BIN can choose binaries. The first side uses representatives, and the second side is expanded using each of all 120 mark permutations. There is no size, order, deduplication, or optional allFour prefilter. The earlier grouped checker partitions by full cut envelope, while the preferred engine uses a certified flux trie (below).

TripodTerminal.sound and shard_sound are ordinary kernel proofs of the implication of a positive Boolean output, including every parsed row in every checked permutation. Cached compatibility is a proved compiler rewrite (csimp), not a C++ lookup. The actual compiled CLI run is separate and trusts the compiler/runtime. The hypotheses use the implemented permutation/bit-mask encodings; a mathematical permutation-to-encoding bridge is separate. A closed compiler-backed Lean theorem for the concrete data would require embedding the exact dataset and a successful native_decide. No such theorem claimed from the CLI. The separate native proof below does not rely on the CLI result.

The preferred engine is sh replay-trie.sh profiles.txt 0 120. TerminalTrie partitions relabeled rows by an actual varying flux bit, never drops a row, and prunes a node only when the AND of every descendant flux has a bit in common with the query. Its ordinary proof shows this prefilter cannot discard a disjoint pair, irrespective of which pivot is chosen. Leaves check both actual flux disjointness and the complete 15-coordinate cut compatibility. TerminalTrieIntegration joins all 120 cases and covers each injective map of the five marks. No C++ function is called by either compiled Lean engine.

The separate literal proof is replay-native.sh. This embeds the exact supplied profiles.txt as a Lean string (the included hash is verified by the script), builds the same Lean checker definitions into a dynamic library using Lean-generated C, and uses Lean native_decide over the actual full typed Boolean checker. Exported same-source symbols accelerate evaluation by avoiding interpreter overhead; there is no hand-written FFI override. Its concrete theorem scope is the 51,807-row table, not closure of that table under all legal trees. The soundness lemmas and permutation enumeration theorem use only ordinary Lean axioms. The evaluated concrete theorem uses standard Lean native computation trust (Lean.ofReduceBool and Lean.trustCompiler). No claim of kernel-only computation.

## Repository replay

From the repository root, use
`lake env bash research/prescribed-cdc-robust-five-terminal-lean/replay.sh`.
This rebuilds the exact C++ input export from the sibling five-mark
generator, checks the 51,807-row digest, and actually evaluates the
literal proof. Generated tables and native build objects are not
stored in this source tree. Run the optional compiled direct CLI
calculation as `CHECK_CLI=1 lake env bash .../replay.sh`. Both the
export and full evaluation may take several minutes.

The meaningful result is a Lean term for the entire zero-flow
terminal certificate, not a check limited to the nine leftover
rows or one label permutation. The remaining issue for
end-to-end Lean is to prove that this input contains every legal
tree state, that its finite masks encode the actual fluxes/cuts,
and finish the graph frontend. This terminal checker does not
certify the separate all-balanced-demand extension.
