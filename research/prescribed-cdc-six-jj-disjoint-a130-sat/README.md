# Fixed lower A130: independent cap-free SAT replay

This supplements the fixed-A130 arithmetic inverse certificate. It is a
separate check of one disjoint-omission J/J shard of the six-mark tree
problem, not a solution of that full omission case or of the open problem.
The complete lower row in the pinned ordered catalogue is at index 130:
`0 0 a050802000000000 282888448008`.

The four role domains are computed by the same required opposite-pair
nondominance and affine-isolation reductions as in the arithmetic packet:
hold role A at 130; roles B, C, D have 14,063, 13,727 and 13,727 allowed
values. The SAT encoder uses a trie of actual old palette profiles for
each role. Membership variables and implication clauses force each
possible pair of old loads into the corresponding endpoint palette
profile; no shared color variable is allowed at the common edge.
Every actual noflow quartet in the domain therefore gives a satisfying
assignment. Valid rank consequences are additionally generated: four
selected affine line directions whose recoding spans the entire even
ten-dimensional space necessarily match, so global noflow excludes
that choice. The rank criterion follows from affine coset addition;
the ordinary Lean fixtures check the basic support and matching gates.
No terminal cut condition is imposed (encoder mode 0); the caps file is
read only to reuse the common parser and contributes no constraints.
This excludes the full conservative Cartesian domains, which is stronger
than restricting to compatible cross-edge choices among B, C and D.

The exact formula has 86,312 variables and 4,440,770 clauses. Its pinned
independent CaDiCaL LRAT is pure RUP: 2,926,023 additions, 22,838,912
positive unit hints, 120,251 deletion records. A compact backward cone
has 571,147 original clauses and 127,963 learned clauses, with
11,338,210 unit inferences. Dropping initial clauses outside this cone
weakens the formula, so UNSAT of the retained subset implies UNSAT of
the full formula. The C++ checker independently replays the entire pure
RUP trace; Lean's `Std.Tactic.BVDecide.LRAT.check` checks the compact
format again through `lean --run`. This is an executable run of Lean's
verified checker, not a kernel-elaborated concrete `check = true`
theorem. The general soundness theorem has only the standard Lean axioms.

Run `./replay.sh ROOTED_PROFILE_CATALOGUE [PROOF_GZIP_OR_DASH [CACHE]]`.
Without a proof, the source invokes CaDiCaL to generate and independently
check fresh LRAT locally. The optional frozen proof is
`JJ-Disjoint-A130-Cap-Free-proof.lrat.gz`; its digest is in the script.
The optional cache must contain hash-pinned residual, profiles, owners
and caps files; omitting it reconstructs all those inputs.
