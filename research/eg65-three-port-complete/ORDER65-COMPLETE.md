# No 65-vertex three-port cubic bipartite arm avoiding 4-, 8-, and 16-cycles

**Scoped theorem.** A finite simple bipartite graph on 65 vertices, with exactly three degree-two ports in one part and every other vertex cubic, has a simple cycle of length 4, 8 or 16. This is a computer-assisted theorem for the stated degree pattern, not a claim about arbitrary minimum-degree-three graphs and not end-to-end Lean.

Assume the three named cycle lengths are absent. Label the port part plus. Degree balance is 3|plus|−3=3|minus|, so the part sizes are 33 and 32.

## Clean hexagon

A clean hexagon meets no port in its cycle or its first shell. The exact [order-65 clean proof](https://github.com/derekblair/math-proofs/blob/e12abc51241d2e944e7c13fb0647e6a88e3e941b/research/2026-12-04/erdos-gyarfas-order65-clean-complete/PROOF-65-CLEAN.md) excludes every such possibility. Its no-ear check covers all 15,035 normalized prefixes in 1,011 exact matching shards. Its ear check covers all 558 canonical representatives with matched fixed-prefix outcomes and a decreasing strict shell-port transfer where applicable. There is no inference from an incomplete or capped search.

## No clean hexagon

Of the 32 minus vertices, at least 26 are untouched by the three ports (at most six neighbors). Keep any 26 such minus vertices and the 30 nonport plus vertices, yielding 78 edges. The retained induced subgraph has no 4, 6, or 8 cycle: a surviving six-cycle could have no neighboring port because every surviving minus vertex is untouched, and so would be a clean hexagon. Passing to the degree-two core preserves edge excess at least 22, and all degrees are at most three. The exact [degree and moment proof](https://github.com/derekblair/math-proofs/blob/e12abc51241d2e944e7c13fb0647e6a88e3e941b/research/2026-12-04/erdos-gyarfas-order65-no-clean-moments/PROOF.md) leaves just the three necessary residual triples (28,26,76), (29,26,77), (30,26,78) in plus, minus, edge order.
- The two-defect (28,26,76) branch has been [completely excluded](https://github.com/derekblair/math-proofs/blob/e12abc51241d2e944e7c13fb0647e6a88e3e941b/research/2026-12-04/erdos-gyarfas-order65-two-defect-complete/PROOF.md).
- The one-defect (29,26,77) branch is excluded by the exact port-star and integer radius packings in the accompanying source. This branch uses only retained-core cycle exclusion and degree data. The earlier 100-orbit result is superseded by the full proof here, not added to its count.
- The pure (30,26,78) branch has been [completely excluded](https://github.com/derekblair/math-proofs/blob/e12abc51241d2e944e7c13fb0647e6a88e3e941b/research/eg65-pure-complete-visible-final/PROOF-VSYM-FINAL.md), all 18 necessary ordinary line profiles.

The two hexagon branches are exhaustive.

## Consequence for the already specified Halin-shore configuration

Combine this with the [order-63 closure and preceding bounds](https://github.com/derekblair/math-proofs/blob/4ea843238a437060f716151974dd1c4e3ecb53a5/research/erdos-gyarfas-order63-three-port-complete/PROOF.md). In that same 15-vertex Halin-shore, two-vertex separator, three nonsingleton same-color bipartite arms configuration of a cubic graph, degree balance forces each arm's order to be odd. None can have order at most 65, so each has at least 67 vertices. Thus the ambient graph has at least **15 + 2 + 3×67 = 218** vertices in this configuration, up from 212. This does not constrain all minimum-degree-three graphs to order 218. It does not exclude arms of order 67 or establish a counterexample graph.
