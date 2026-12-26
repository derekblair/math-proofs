# The Clebsch obstruction needs four adjacency-profile roots

**Status.** Written reduction and exact rational census, not a general sparse-half bound and not Lean-verified. This tests the root family for Erdős Problem #128, whose sharp 1/50 bound remains open.

The [published Razborov argument](https://www.mathnet.ru/links/ca8790791e8d1930270b09a7b915cb53/sm9615_eng.pdf) identifies Clebsch as the extremal example for the one-edge split. An unrefereed November 2026 claim is indexed as [aiXiv:2611.03317](https://aixiv.online/abs/2611.03317); its [author's finite-certificate report](https://gocheckyourself.org/reports/gcy-erdos128-0253-v1/) claims an overall 0.0253 bound and records 3/128 as the Clebsch obstruction for its particular nonadjacent-pair family. We have not replayed that report or independently verified its overall bound. Here the obstruction is for **arbitrary** cell weights and every tuple of up to three roots, and it is removed by a specific induced-matching intersection on four roots.

## Definition and exact threshold

For ordered roots r_1,...,r_t, the adjacency profile of v is its t-bit list of adjacencies to the roots. A profile half chooses a weight in [0,1] for each profile, has total mass n/2, and costs the sum of the products of endpoint weights over unordered edges. The rule uses no indicator marking a root itself or recognizing its clone class by nonlocal data.

Use the 16 vertices of F_2^4, with xor adjacency in {1,2,4,8,15}. This is the Clebsch graph in its five-generator form. The exact minima by root type, before dividing by 16², are:

| Roots | Induced edges | Minimum cost |
| --- | ---: | ---: |
| 1 | 0 | 960/121 |
| 2 | 0 | 6 |
| 2 | 1 | 27/4 |
| 3 | 0, 1, or 2 | 6 |

Thus every at-most-three-root profile half costs at least 3/128 after normalization, strictly above 1/50. This is not only a restriction on uniform padding or thinning: the finite optimization allows arbitrary real profile weights. For a balanced blowup the same computation scales exactly when roots are taken from distinct classes. Repeated root classes just duplicate profile bits and do no better. Changing or individually treating only the at most three rooted vertices in a blowup does not remove the asymptotic obstruction; their incident-edge contribution is O(n), and restoring the missing fractional mass changes cost by another O(n).

The exact calculation in [check-clebsch-root-profiles.py](check-clebsch-root-profiles.py) follows from two reductions:

1. The five xor generators sum to zero and any four are independent. All permutations of them extend to automorphisms, as do translations. For triples inducing a path translate its middle vertex to 0 and choose two generators. For a single-edge triple translate an endpoint to 0; the isolated vertex is the sum of two generators other than the edge generator. For independent triples translate one to 0; the other two are distinct two-generator sums with one generator in common (disjoint generator pairs would sum to a generator and be adjacent). Thus one representative for each induced type suffices.
2. Every nonzero profile cell is independent by triangle-freeness. If two such cells have fractional weights, exchange mass between them with the total fixed. Their own cells have no quadratic term, and the cross term is concave in this exchange. Some endpoint of the feasible interval therefore does not increase cost and makes one cell integral. Repeat until at most one nonzero cell and the zero cell are fractional. Enumerating integral cells leaves a single interval and a quadratic polynomial, solved by its endpoints and any interior minimizing vertex with exact fractions.

For four roots take 0,1,6,7, an induced matching with edges 01 and 67. Intersect the two edge-neighborhood unions:
`
A=(N(0) union N(1)) intersect (N(6) union N(7)).
`
This is a profile-constant set on eight vertices and spans exactly four edges, so its normalized cost is 1/64. An exact enumeration of all 12,870 integral halves obtains the same minimum, with 10 minimizers. Individual-vertex pipage shows the unrestricted fractional optimum is integral for this even-order graph; hence 1/64 is also the exact optimum over four-root profiles, and four is the first depth that can cross 1/50 on Clebsch. The symmetric-difference adjacency lets the exact script additionally replay the intersection counts for all distinct edge pairs with disjoint endpoints.

## Consequence for a level-eight certificate

For an arbitrary triangle-free host and a rooted induced matching ab,cd, define A by the same intersection. Let s be its mass and E_A, E_cross, E_B the normalized unordered edge weights on A, across, and on the complement. For target c, having no sparse half implies a strictly positive root-coefficient polynomial:
- If s >= 1/2, uniform thinning gives `E_A/4 - c*s^2 > 0`.
- If s <= 1/2, fill from the complement uniformly. Clearing denominators gives `(1-s)^2 E_A + (1/2-s)(1-s) E_cross + (1/2-s)^2 E_B - c*(1-s)^2 > 0`.

These use four roots plus at most four extra vertices: E terms use two, and the s degree is at most two. In particular the first depth that escapes the Clebsch obstruction can enter a level-eight flag search without raising census order. The two regimes must be assigned consistently per root tuple, not summed under incompatible root classifications. The roots exist in every putative counterexample by Razborov's induced-matching-free theorem. His paper also uses four induced-matching roots for the Gewirtz example, but there takes the union of four neighborhoods minus their roots, not this intersection of two unions. A new general certificate, an all-weighted Clebsch theorem, priority, and Lean verification are not established here.
