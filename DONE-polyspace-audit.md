# Polynomial-space audit complete · 2026-12-14

[Draft PR #412](https://github.com/derekblair/math-proofs/pull/412) is stacked on [draft #176](https://github.com/derekblair/math-proofs/pull/176), branch `research/polyspace-linear-extension-counting` at `19993e739d928890d8bd1603d136a6f1a82516f1`. [Audit, proofs and reproducible checks](research/reports/2026-11-29-polyspace-poset-algorithms/AUDIT-20261214.md).

**Keep the plain-count bound of $O^*(2.47144^n)$ deterministic bit time in polynomial space.** Branch C leaves one residual unit per untouched group, and the second maximal matching prevents any cross comparison among those units. The audit uses greedy maximal matchings throughout. The draft's maximum initial matching also works.

| Refinement | Base | Mathematical audit |
|---|---:|---|
| Base counter | 2.4889 | SURVIVES |
| Singleton volume | 2.478 | SURVIVES |
| Paired volume | 2.4749 | SURVIVES |
| Nested matching, including C | 2.47144 | SURVIVES |
| Jump histogram and minimum jump | 2.4889 | SURVIVES |

All five integer inequalities passed. The independent counter agreed with subset DP on 437,987,735 labelled orders through eight vertices and 6,000 seeded samples through twelve. C was selected 131 times in the random set. Separate forced-branch fixtures passed. Peak process RSS on the four 20-label probes ranged from 4,036 to 4,148 KiB. The general space bound follows from the storage argument.

Lean and leanchecker checked [the two-slot pair identity](research/reports/2026-11-29-polyspace-poset-algorithms/PairDeadline.lean). The full algorithm and its resource bounds remain written mathematics. A finite deadline argument gives a credible path to further kernel work, so retain this priority.

The prior-art result is **NO_MATCH_FOUND_WITHIN_DOCUMENTED_SCOPE** below the 2.7693 reported in [Kozma–Tan §6](https://arxiv.org/html/2611.23653v1#S6) for general exact polynomial-space counting. Their [abstract](https://arxiv.org/abs/2611.23653v1) gives $2\sqrt2$ with upper bound 2.829. No priority claim.

**Next single step** — Prove the Lean equivalence between extensions after adding a fresh unconstrained label and pairs consisting of an old extension and one insertion gap. Section 9 of the audit gives the statement and dependencies.
