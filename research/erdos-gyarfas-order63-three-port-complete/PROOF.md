# Order 63 is impossible for the three-port bipartite arm

**Theorem.** A finite simple bipartite graph on 63 vertices, with exactly three degree-two ports all in one part and every other vertex cubic, contains a simple cycle of length 4, 8, or 16. This is a scoped computer-assisted theorem, not an end-to-end Lean proof.

Assume for contradiction that all three lengths are absent. Put the ports in the plus part. Degree balance gives `3|plus|−3=3|minus|`, hence part sizes 32 and 31.

## Clean hexagon

A hexagon is clean if neither it nor its distance-one shell meets a port. The [complete clean-hexagon packet](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-order63-clean-hex/PROOF.md) handles existence of a clean hexagon, splitting by whether a first-shell ear exists. It covers all 15,035 no-ear representatives in 908 complete shards. The ear side covers 558 representatives with 304 complete searches and 254 strict static transfers, using the independently closed no-ear branch and decreasing shell-port induction. Neither caps nor discarded pilots are used.

## No clean hexagon

Delete the plus ports and their minus neighbors. Use the precise deletion and retained-label choice in the [conditional deletion and moment reduction](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-conditional-order63/PROOF.md) and its cited three-port setup. That reduction supplies the 29-by-25 subgraph with 75 edges and girth at least ten. In particular every surviving hexagon would have been clean in the original graph, a contradiction. Peel to the minimum-degree-two part. The exact moment proof reduces the resulting residual to the triples (27,25,73), (28,25,74), and (29,25,75), where coordinates are plus points, minus lines, and edges.

* The [two-defect quotient](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-conditional-order63-two-D/PROOF.md) excludes (27,25,73).
* The [one-defect completion](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-one-defect-completion/PROOF-INVISIBLE-C1.md) combines the previous 110 exclusions with 19 complete literal/cold replays, covering all 129 necessary signatures for (28,25,74).
* For (29,25,75) all minus lines are cubic. The moment roster yields exactly the following 13 line profiles and 138 necessary point signatures. Each row links to its exclusion packet, not to a partial or capped run.

| Line profile | Signatures | Evidence |
| --- | ---: | --- |
| `(1,24,0,0)` | 1 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-conditional-order63-pure-profile1/PROOF.md) |
| `(2,22,1,0)` | 3 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-profile2/eg-arm63-pure-profile2-exact-proof.md) |
| `(3,20,2,0)` | 10 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-3-20-2-0/PROOF.md) |
| `(3,21,0,1)` | 1 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-conditional-order63-pure-profile3/PROOF.md) |
| `(4,18,3,0)` | 23 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-4-18-3-0/PROOF.md) |
| `(4,19,1,1)` | 3 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-profile4/eg-arm63-pure-profile4-c3-exact-proof.md) |
| `(5,16,4,0)` | 35 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-5-16-4-0/PROOF.md) |
| `(5,17,2,1)` | 5 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-profile5/eg-arm63-pure-profile5-c3-exact-proof.md) |
| `(6,14,5,0)` | 38 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-6-14-5-0/PROOF.md) |
| `(6,15,3,1)` | 5 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-6-15-3-1/PROOF.md) |
| `(7,12,6,0)` | 12 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/2026-12-04/erdos-gyarfas-arm63-pure-7-12-6-0/PROOF.md) |
| `(7,13,4,1)` | 1 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-conditional-order63-pure-visible/PROOF.md) |
| `(8,10,7,0)` | 1 | [Exact proof and receipt](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-conditional-order63-pure-visible/PROOF.md) |

The last grouped-profile replay covers 1,604 canonical visible bases, 76,655 complete ordinary skeletons and 16 surviving saturated-root configurations. Independent root replay reproduces all final counters; a separate literal oracle checks the compressed path and attachment tests. This completes the pure residual, and the two hexagon branches are exhaustive.

## Scoped separator consequence

Combine the order-63 closure with the [earlier complete arm bounds](https://github.com/derekblair/math-proofs/blob/8f9fe7729ae28583340ae9a4f7211f64bd7d55a0/research/erdos-gyarfas-order61-three-port-complete/PROOF.md) through 61. In the previously specified cubic 15-vertex Halin-shore, two-vertex separator configuration with three nonsingleton same-color bipartite arms, each arm has odd order by degree balance and therefore now needs at least 65 vertices. The ambient graph has at least **15 + 2 + 3×65 = 212** vertices, up from 206 in this configuration.

This does not address order 65, arbitrary cubic bipartite graphs, other separator configurations, or unrestricted Erdős–Gyárfás. For comparison, the scopes in [Tranquilli (2026)](https://arxiv.org/abs/2608.02675) and [Ducoffe–Dumitru (2026)](https://arxiv.org/abs/2609.28594) are whole graphs, not this degree-two-terminal arm family; their general finite-order claims are not replaced by 212. The Lean receipts in this series cover static transfer components only, not exhaustive graph or residual coverage.
