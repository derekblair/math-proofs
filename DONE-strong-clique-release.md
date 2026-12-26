# Strong-clique release handoff

14 December 2026 · [Draft PR #411](https://github.com/derekblair/math-proofs/pull/411)
· [Release packet](research/dossiers/even-cycle-strong-clique/RELEASE-PACKET.md)
· [Pinned reader note](https://github.com/derekblair/math-proofs/blob/335ac12848b89d4312b9e6ede108da8ab6497860/research/dossiers/even-cycle-strong-clique/NOTE.md)

**Verdict.** Retain the boundary correction and the eight-cycle profile.
**NO_MATCH_FOUND_WITHIN_DOCUMENTED_SCOPE** for a prior external
refutation. The [dated screen](research/dossiers/even-cycle-strong-clique/SEARCH.md)
supports no priority claim. No merge, external correspondence or submission.

**Lean evidence.** The 13-vertex example has maximum degree six and
23 strong edges, exceeding 21 in [Cranston's Conjecture 29](https://arxiv.org/pdf/2210.05915v4#page=20).
For every $k\ge3$ the excess at $2k-2$ is $k-2$ in the witness.
The new `BoundaryIso.iso` checks that #171 and #185 describe the same
graph. The exact C8 maxima at caps 0–6 are 0, 1, 5, 10, 14, 19, 23,
then $7d-21$. The profile uses #157's recorded kernel replay of all 123
modules. Its source manifest matched, and the profile definitions and
degree-six witness were rechecked here.

The large-degree proof, corrected matching lemma, C6 chain from seven
and draft #177 from five passed targeted checks. The latter independently
establishes $5d-10$ for every cap $d\ge5$ without SAT assumptions.
The [replay guide](research/dossiers/even-cycle-strong-clique/REPLAY.md)
separates new and historical checks.

**Limits.** Correct #410's sharpness wording. The hairy clique realizes
the value throughout the proposed repair. For general $k$ the upper
theorem starts at $f(k)=4k-2$ for $3\le k\le9$ and
$f(k)=\lfloor22k/5\rfloor-4$ for $k\ge10$. Uniqueness starts one higher
and concerns only selected edges on their endpoints. The repaired
interval $2k-1\le d<f(k)$ remains open in these Lean results for
$k\ge5$, including the written and computational C10 claim at 9–17.
The C6 cap-four upper bound remains conditional. No general optimality
claim is made at the failed endpoint.

**Next step.** Bossman should adjudicate the pinned note for release
with the corrected scope. All external contact stays with Bossman.
