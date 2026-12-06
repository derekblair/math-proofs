# Neon brief 171: brainstorm a compact certificate for (3,4) vector 171 (read-only)

Rules: read-only on all repo files. Python only as `nice -n 19 timeout 600 bash -c 'ulimit -v 1500000; python3 ...'`.
Scratch and output only in /workspace/research/STRC6/k4d9_lrev_scratch/. No lean/lake. Write the final answer to
/workspace/research/STRC6/k4d9_lrev_scratch/BRAIN_171.md.

## The vector
nu3/q34/vectors_55.json index 171: key `55/13_13/F2/[6, 8, 8]`, Q = F55_13_13, q = 10,
cq = two disjoint K5 on Q (0..4 and 5..9, as C-edges), F = [(0,1),(0,2)], m = [6,8,8].
Setting: lean_probe/src/K4D9U3/World.lean `Hyp` (read it). Important: F lists the NON-edges of G[U]: G[U] = K3 − F, so
u1 ~ u2 and u0 is not adjacent to u1, u2. m_x bounds |N^C(u_x) − U| (those C-neighbours may lie outside Q). G is C8-free, Δ ≤ 9,
C ⊆ G is a strong clique (SC). The label of a Q vertex a is its G-adjacency set to U (8 labels, bitmask).
Existing certificate machinery: K4D9U3/CertX.lean (chkX/recL), K4D9U3/R6.lean, K4D9R/R7.lean (recL7 + c8ok on known U+Q
adjacencies, not_hyp_of_rec7), emitter nu3/q34/emit6_3.py (from mk_emit6_3.py), context nu3/q34/ctx3.py.
The tree emitter ran 5 h and reached 1.42M leaves (226k closed by R7 C8 leaves, 0 R6, rest CertX) with no end in sight.
That is far too large (>14k Lean modules). Available symmetry tools: K4D9U3/Aut.lean (`Hyp.relabel` for U by Aut(F)).

## Questions
1. Symmetry. Aut = (S5 × S5) ⋊ Z2 on Q (K5 swap) × Z2 on U (u1 ↔ u2; it fixes F and m). Design a Q-relabel lemma
   (`Hyp.relabelQ`: e ∘ τ for a τ preserving cq) plus a canonical form: labels sorted within each K5 (e.g. via Mathlib
   `Tuple.sort`/`Tuple.monotone_sort`), K5 blocks lex-ordered, and optionally u1 ↔ u2 canonical. Specify how the recL-style tree
   should prune non-canonical branches soundly (an extra "order" closure arm, or enumerate label multisets directly).
   Estimate the leaf count: port the emitter's closure test to Python on multisets (C(12,5) = 792 per K5) and count the
   closed and open canonical leaves, within the resource limits.
2. Structural lemma. Look for a hand argument that kills 171 outright or nearly so: C8 patterns through u1–u2 and
   paths inside the K5s, e.g. u1-a-x-b-u0-c-y-u2 (a,x,b in one K5, c,y in the other) or all-in-one-K5 variants; degree counting
   (Δ ≤ 9: each K5 vertex has 4 C-neighbours inside); strong-clique constraints between U's C-edges and the K5 edges; and n_1, n_2 ≥ 8.
   Check any proposed lemma exhaustively in Python against all labellings (canonical form is fine), and report the labellings
   it leaves open.
3. Recommend one route with a Lean sketch: lemma statements, which existing theorems to reuse, and an estimated module count.
Mark each claim VERIFIED (by script) or CONJECTURE.
