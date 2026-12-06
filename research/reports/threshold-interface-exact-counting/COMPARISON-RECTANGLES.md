# Count threshold comparison patterns without monomial expansion

For n=a+b Boolean inputs, m bottom linear threshold gates with signed integer weights, and any efficiently evaluable Boolean upper function of their outputs, a deterministic exact counting algorithm runs in bit time
```
 poly(input size) (2^a + 2^b) · binom(ceil(log2(2^a+2^b))+m, m).
```
It can compute the right-side count for *every* left assignment, not just the scalar total. There is no rank, score-support, disagreement-width or coefficient-size condition beyond input bit length. A refined bound replaces m by the depth of any supplied decision tree for the upper predicate, regardless of which bottom gate is queried next. This is an alternative worst-case algorithm in the small-interface regime, not a general improvement for all depth-two circuits.

## Both cross directions cost one combined record volume

Represent each right assignment by point p with coordinate −v_i and each left assignment by a marked query q with coordinate u_i−θ_i. The i-th threshold answer is [p_i≤q_i]. Use disjoint record types even if identical vectors occur. A recursive rectangle consists of two lists of records and the remaining state of the upper predicate. If the predicate is constant in this state, its contribution is |points| per query for true, or zero for false. A rectangle without one record type contributes nothing.

Otherwise select the next unresolved coordinate i. Sort the union by that coordinate, with points before queries on equal values, and split the sorted records into halves. This partitions the original pair set into four disjoint rectangles:

* Same half, either half: the coordinate remains unresolved.
* Lower points with upper queries: the coordinate is true.
* Upper points with lower queries: the coordinate is false (strict, due to the tie order).

In the cross rectangles fix that bit, or advance to the corresponding upper decision-tree child. The two cross rectangles use disjoint records, and their total volume is at most that of the original rectangle. The same-half rectangles likewise partition the records, each with at most half rounded up. Thus counting both cross outcomes does not multiply the normalized recurrence by two. Traverse depth-first and write the counts into the original left-query bins.

For a node with N records, L=⌈log₂ N⌉ and depth d remaining, normalize cost by N. Same-half calls reduce L by one; both fixed-coordinate calls together reduce d by one at total record weight at most N. Node work is polynomial per record (sorting, indices, path bits, record accounting). The normalized bound is polynomial times binom(L+d,d), by Pascal induction. More explicitly, the total of record volumes over all nodes is at most N(L+d+1)binom(L+d,d): use the same-half and cross partition bounds and assign the extra polynomial factor's one-step slack to the current node. Nodes with one record type can stop earlier. Integer projection bit-length grows by only O(log n); counts use at most O(n) bits. A fixed gate order yields depth at most m and requires no actual truth-table or decision-tree expansion: store the bits fixed so far and evaluate the given upper function only at a leaf.

## Concrete parameters and distinction from known work

For a balanced split L=n/2+O(1). For m=o(n), this is 2^(n/2+o(n)). For m≤n/10 it is O*(2^(0.9n)); the conventional entropy upper exponent is 0.890014n+o(n), and the simpler exact inequality 6^6/5^5<16 also gives 0.9. For m≤n/7 the same entropy analysis gives 0.991275n+o(n), with arbitrary upper Boolean logic on the m gate bits. These are worst-case linear-interface bounds for this direct algorithm. Evaluating each accepted gate pattern or each multilinear monomial in a separate dominance run is unnecessary.

The median same-half/cross recurrence for a *single* dominance pattern is classical, e.g. [Impagliazzo, Paturi and Schneider](https://arxiv.org/abs/1212.4548) and [Chan](https://tmc.web.engr.illinois.edu/high_ors3_17.pdf). [Suguru Tamaki](https://link.springer.com/chapter/10.1007/978-981-96-0668-9_20) give exact deterministic #SAT for much larger subquadratic depth-two threshold circuits with a different, sublinear exponent saving. [Alman, Chan and Williams](https://arxiv.org/abs/1608.04355) independently treat broader threshold circuit classes with different parameters. The comparison here is the explicit bound and arbitrary upper predicate; it is not a claim of a best known algorithm over all regimes, first discovery, or a new circuit lower bound.

This framework has a basic black-box limit: with bottom gates the n input bits and upper function provided only as an oracle, a zero-error exact counting algorithm must query all 2^n bit patterns in the worst case. An unqueried pattern can be changed without changing the transcript. This does not constrain algorithms using a succinct circuit description of the upper predicate, and it identifies why such structure is needed beyond a sufficiently small interface.

## Checks

Run `node comparison-rectangle-replay.js`. It checks 620 signed/threshold scenarios against literal evaluation, 6,424 left rows, 69,429 assignment pairs, and the exact recursion volume bound on each. It includes equal coordinates, high-bit weights, short-circuit upper decision trees, and 3,786 nodes with both cross types nonempty. `lean ComparisonRectangles.lean` (Lean 4.34.1) checks the generic four-way additive identity with the two cross decisions, with only propext and Quot.sound. The full algorithm and asymptotic proof are not formalized.
