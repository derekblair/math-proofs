# Intrinsic graph criteria for cubic girth at least five

The signed rotation parameter minimizes a finite cost over all cyclic port orders and edge twists. Write c for the number of graph components and gamma_* for that cost (the truncated natural value of 2c minus the signed combinatorial Euler characteristic). The signed girth-five base is pinned by exact digest. No identification with minimum topological embedding genus is formalized here.

Lean proves two graph-only criteria with no chosen map, face list, or packing as input. First, n>56 max(0,gamma_*−2c)+14 nu_5 implies a simple C8 or C16, where nu_5 is the maximum vertex-disjoint C5 packing in the underlying graph. Counting all C5s gives a separate weaker corollary. Second, n>8 c_6+50(gamma_*−2c) forces a simple C8 alone, where c_6 is the undirected C6 census. This includes a separately formalized C6-free corollary. The core no-C8 argument shows that short facial pentagons are disjoint and cannot mate consecutive slots in any other face, and bounds short face counts via intrinsic graph cycles.

The pinned full proof passed clean Lean 4.27.0 with the listed Mathlib revision. Only the inherited finite short-face atlas uses Lean.ofReduceBool and Lean.trustCompiler. The dependency and exact replay procedure are in ASSEMBLY.md. SEPARATION.md gives explicit independent graph controls showing why the sparse-hex bound is genuinely different from the packing bound.

The separate THIRTY-PROOF.md strengthens the sparse-hex threshold to n>6 c_6+30(gamma_*−2c) if C8 *or* C16 suffices. That global geometric extension is written, not fully formalized. Its arithmetic, Fin7 rotation lemma and finite local 5/7 pair fixtures replay independently. Neither it nor the two Lean theorems resolves the general Erdős–Gyárfás conjecture. The respective scope is not an absolute priority claim.

Run bash replay.sh with the pinned Lean and Mathlib LEAN_PATH, Python 3, and Node.js. Use RESEARCH_BASE only to point to an exact local copy of prior source directories.
