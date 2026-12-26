# Four-root profile halves do not get past Higman–Sims

**Status:** exact finite census and written reduction to rational quadratic minimization, not Lean-verified or independently reviewed. The sharp Erdős #128 bound remains open. This rules out a particular proof architecture, not the conjecture.

The [Clebsch calculation](CLEBSCH-ROOT-DEPTH.md) shows that a fourth adjacency-profile root is necessary there and is sufficient, using an induced matching. It is natural to add that template to the level-eight certificate search. But it cannot be the only new source of candidate halves: on Higman–Sims, even the best choice of four roots with arbitrary cell weights exceeds the conjectured target. This remains true on all balanced blowups, since the adjacency-profile cells extend by clones and all costs scale quadratically.

The exact [standalone replay](check-srg-root-profiles.py) checks these quantities, with unordered edge costs normalized by n² in the last column:

| Host and root family | Root sets or edge pairs | Distinct labeled quotient signatures | Exact edge objective | Normalized |
| --- | ---: | ---: | ---: | ---: |
| Higman–Sims, all four-element root sets | 3,921,225 | 43 | 10552/49 | 1319/61250 |
| Higman–Sims, induced matching | 154,000 | 1 | 220 | 11/500 |
| M22, induced matching | 55,440 | 1 | 128 | 128/5929 |
| Gewirtz, induced matching | 15,120 | 3 | 8509/144 | 8509/451584 |

An arbitrary root ordering cannot improve the optimum, as it only permutes the profile labels. Having fewer roots cannot improve it either, because one can ignore extra coordinates of a larger tuple's profile. The M22 and Gewirtz rows use fractional mass n/2, not a rounded half, so in particular they apply to balanced even-order blowups. A restriction that does not treat individual roots uniformly can still change the finite graph computation; bounded exceptions at the roots alone do not change an asymptotic blowup bound.

## Exact certificates

The replay generates the 77 hexads by enumerating all 4096 binary cyclic Golay words, extending by parity, selecting weight-eight words through two fixed positions, and deleting those positions. It checks each three-subset of the 22 remaining points lies in exactly one hexad. The standard [Higman–Sims 1+22+77 graph](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r77/pdf/) then joins a special vertex to all points, points to their incident hexads, and disjoint hexads to one another. M22 is the induced graph on the hexads; Gewirtz omits all hexads through one fixed point. Every degree and every adjacent/nonadjacent common-neighbor count is also checked.

For each root set, count the 16 cell sizes and the unordered cell-pair edge counts. Identical signatures can be processed once because they give the same objective and constraints. The C++ census deduplicates by all 152 counts, not just by equal hashes. The Python replay uses fractions and the same pipage argument as for Clebsch: all nonzero profile cells are independent, so one may leave at most a single nonzero cell fractional, besides the zero cell. With full cells fixed, the remaining one-dimensional quadratic is minimized using exact rational endpoints and, when in the interval and convex, its interior vertex.

For example, the global Higman–Sims optimum occurs with roots (1,2,30,32) in the replay labeling. Set profile masks 1,3,4,9 to weight one and mask 0 to 2/7; all others zero. The four full cells have 42 vertices in total, and mask 0 has 28. The resulting mass is 50. This attains 10552/49 edges, strictly more than 200.

An ordinary half need not have this restriction. Razborov's [published proof, §4.4](https://www.mathnet.ru/links/ca8790791e8d1930270b09a7b915cb53/sm9615_eng.pdf) already supplies a Higman–Sims half below 1/50. Thus the obstruction comes from local information, not from the graph lacking a sparse half. An eventual general certificate at the conjectured threshold could combine local halves with another construction; it cannot rely solely on assuming every graph that admits such profiles has one below 1/50. A matching direction for this host is to use more roots. The direct replay now includes an eight-root half with 50 vertices and 196 edges (normalized 49/2500). Use roots (75,34,56,70,83,13,5,27) in this order and select exactly the profile masks 0,1,7,8,9,16,17,18,19,20,21,32,40,104,128,136,160,200. This witness was found computationally but is checked by literal adjacency counts, without an optimizer. The threshold check below rules out five roots too. Thus the least root count to reach 1/50 on Higman–Sims lies from six to eight. Depths six and seven are not resolved. No sharper general constant, priority claim, or unconditional level-eight theorem follows.

## Five roots still do not suffice

Every root configuration can include vertex 0 after an automorphism: the standard Higman–Sims graph is vertex-transitive (indeed rank 3; see [Hafner](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r77/pdf/)). Root order does not matter. This leaves C(99,4)=3,764,376 rooted choices and 208 exact labeled quotient signatures. All were checked at the threshold 200, with no admissible profile half at or below it. The conclusion also applies to fewer roots and balanced blowups.

[The integer threshold checker](check-hs-five-roots.cpp) uses the same pipage reduction, but avoids rational arithmetic at each of the billions of branch nodes. Fix which nonzero cell may be fractional, or choose no such cell. Branch on full inclusion or exclusion of all other nonzero cells, maintaining the cost and degree contribution from already full cells. The remaining objective terms are nonnegative. The optional pruning bound ignores remaining-to-remaining edge costs and fills the outstanding mass by fractional knapsack from the current marginal costs. It is a relaxation, so pruning above 200 cannot lose a solution. At a terminal node, the required mass gives an interval for the one possible fractional nonzero cell. The residual cost minus the target is a quadratic after a positive denominator is cleared. Check its endpoints, and if convex, its stationary point when internal. All comparisons are exact integers.

From this directory, with Python and a C++17 compiler already installed:
```sh
c++ -std=c++17 -O3 check-hs-five-roots.cpp -o /tmp/check-hs-five-roots
python3 check-srg-root-profiles.py --emit-hs | /tmp/check-hs-five-roots 200
```
Observed terminal line: `no witness 200 208 3764376 5802053949`. A separate depth-four control at thresholds 215 and 216 rejected and accepted respectively, agreeing with the existing exact rational value 10552/49. This threshold checker does not compute the optimum above 200, and does not establish a lower bound at six or seven roots.
