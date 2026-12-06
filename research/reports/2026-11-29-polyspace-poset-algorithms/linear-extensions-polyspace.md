# Exact polyspace linear-extension counting in O*(2.4889^n) time

We give a deterministic exact algorithm for the number of labeled linear extensions of an arbitrary explicitly supplied n-element poset. It runs in **O*(2.4889^n)** bit time and polynomial space; O* suppresses polynomial factors in n. It is not an approximation, parameterized-width result, or exponential-space claim.

[Kozma and Tan, arXiv:2611.23653v1](https://arxiv.org/html/2611.23653v1#S6) give a detailed O*((2√2)^n) polynomial-space algorithm and report a 2.7693^n refinement in §6 without complete details. [Oka, arXiv:2608.19505v2](https://arxiv.org/abs/2608.19505v2) gives a different, faster O*(33^(n/6)) algorithm using exponential space. The comparison here is to the stated **polynomial-space** bounds. It is not a literature priority claim.

## 1. Count partial maximal-antichain extensions in one vector

Let Q be a poset and A a collection of optional labeled vertices, independent of each other, with only lower predecessors in Q. For 0≤k≤|A| define F(Q,A;k) to be the sum of the numbers of linear extensions of Q∪S over all k-element S⊆A. All vectors are for labeled subsets; there is no division by an automorphism count. Only induced relations in the current instance are used.

Compute a whole vector F(Q,A;·) at once. If Q is empty, its k-th entry is binom(|A|,k)·k!. If Q={x}, partition A into free and x-constrained vertices. For i free and j constrained choices, multiply the two subset-choice counts by (i+j+1)!/(j+1): among the j constrained choices and x, x must come first, with other labels unrestricted. These cases take polynomial time.

Otherwise put q=|Q| and enumerate each ideal L of Q of size floor(q/2); R=Q−L is nonempty. Let E⊆A be the optional labels all of whose Q predecessors are in L, and B=A−E. Compute F(L,E) and F(R,B) once each, restricting predecessors to the corresponding core. The contribution of L to output k is the sum, over i+r+j=k, of
```
F(L,E;i) · F(R,B;r) · binom(|E|−i,j) · (|R|+r+j−1)!/(|R|+r−1)!.
```
Here the first i selected E labels are those on the left, r labels are selected from B in the right, and j as-yet unused E labels are selected for insertion on the right.

**Bijection.** In an extension being counted, the first floor(q/2) Q-labels form one unique ideal L. Cut immediately before the first R label. All selected B labels must be on the right; even after ignoring selected E labels, any extension of R with selected B begins with a core R label, since each B label still has an R predecessor. The selected E labels to the right have all predecessors on the left. They may be inserted into any of the |R|+r slots after the first right label, with arbitrary order, but never before that first label. Given the chosen j labels, there are (|R|+r+j−1)!/(|R|+r−1)! such labeled insertions: choose j positions among |R|+r+j−1 and order the j labels. Conversely the construction meets every constraint. The cut is uniquely recoverable after deleting the inserted E labels and fixes the entire prefix, so every labeled extension of every allowed selected subset is counted exactly once. In particular neither the identity of the last label in L nor the identity of the first in R has to be enumerated separately at each node.

## 2. Polynomial-depth space and the inner time

Fixed-cardinality ideals can be enumerated with polynomial delay and space. In the unresolved induced order choose a minimal vertex; either take it, or exclude it and every unresolved successor. This generates ideals uniquely. Stop a branch if the remaining problem has fewer vertices than requested; if it has exactly the requested count, take all. Any surviving branch extends to an ideal of the remaining size by taking a prefix of a topological order. Thus the enumeration visits only polynomially many nodes per output, including immediately rejected sibling branches.

The number N(q) of inner calls, ignoring polynomial work per child pair, is at most
```
N(0)=N(1)=1;
N(q) ≤ 1 + binom(q,floor(q/2)) (N(floor(q/2)) + N(ceil(q/2))).
```
It is at most 4^q. The cases 0,1,2,3 are immediate using N(2)≤5 and N(3)≤19. For even q≥4 the central binomial coefficient is at most (3/8)·2^q, and for odd q≥5 at most (5/16)·2^q; each ratio decreases in its same-parity sequence. The inductive children then use at most (3/4)·4^q and (25/32)·4^q respectively, leaving room for the current call. This avoids a quasi-polynomial factor from repeating a child call for every degree i,r,j.

A comparability matching improves the full recursive bound, not only its first split. Write g=2/3 and Φ(q,r)=4^q g^r when r disjoint matched pairs are tracked in a q-element subproblem. For the left child keep all pairs with both endpoints in L, for the right all pairs with neither endpoint in L. Fix a side. Relax the split ideals to triples of legal membership choices per matched edge, with weights 1,1,g for whether that edge survives on the chosen side; other vertices have two choices. Thus the sum of survival weights for that side is at most 2^(q−2r)(2+g)^r=2^q g^r, because (2+g)/4=g. Summing both sides' child potentials gives at most (5/2)Φ(q,r) after accounting for floor/ceiling (2 when q is even, 5/2 otherwise). The recursion has only O(log(q+1)) levels, so the factor (5/2) per level is polynomial in q. This proves a bound O*(4^q (2/3)^r), with no need to actually compute or pass a matching. Each node's ideal enumeration has polynomial delay as above; even a 2^q scan would cost at most its own Φ because r≤q/2.

There are O(log(n+1)) simultaneous levels, and the algorithm streams ideals rather than keeping a table of visited subsets. Each level stores polynomially many n-bit sets, counters and a constant number of length-O(n) exact integer vectors. Entries, nonnegative summands and accumulated counts are at most 2^n n!, so have O(n log(n+1)) bits. Factorials and exact binomial coefficients also have polynomial bit length. The input, transitive closure, recursion and arithmetic all use polynomial space (an O(n² log²(n+1)) bit bound follows with a bitset implementation). None of the separate recursive subproblems is memoized.

## 3. Outer midpoint split and two matching bounds

For P, loop over ideals I of size floor(n/2) and sum e(I)e(P−I), using the unique midpoint of each linear extension. Compute e(I) by running the above subroutine on Q(I)=I−Max(I), A=Max(I), and taking degree |A|. For the complement reverse the order so its minimal vertices play the same role. Empty sets and one-element inputs use the direct bases.

Let M be a maximum comparability matching of P, m=|M| and μ=m/n. Its unmatched set U is an antichain (a maximal matching would also make U independent). For the left sum put
```
Ψ = Σ_I 4^|Q(I)| · (2/3)^r(Q(I)),
```
where r(Q(I)) is its induced comparability-matching number. The right sum has exactly the same upper bounds by duality, up to constant factors for the ceiling midpoint.

**Bound A.** An ideal is determined by its maximal vertices. Such a set contains at most one label from each matched pair, so its weighted enumeration, with weight 1/4 per selected label, gives
```
Ψ ≤ 2^n (3/2)^m (5/4)^(n−2m) = [(5/2)(24/25)^μ]^n.
```

**Bound B.** Condition on T=I∩V(M), with t=|T|. Let a count the unmatched labels forced inside by being lower than a label of T; unmatched labels above an omitted matched label are forbidden. The two sets are disjoint because T is an ideal of the induced matched-vertex poset. There are at most f=n−2m−a free candidates; each included free vertex has no chosen successor, so it is maximal. Exactly K=floor(n/2)−t−a free labels are needed, and there are at most binom(f,K) choices. Ignore invalid K. For every full matched pair selected into T, either its upper label is maximal, saving 1/4, or both endpoints lie in Q(I), supplying a factor 2/3 from the matching there. These savings are independent over the disjoint matched pairs, and separate from the free maximal labels. If c is the number of such full pairs, the weighted cost per choice is therefore at most 4^(t+a)(2/3)^c.

For z=1/3 use binom(f,K)≤(1+z)^f z^(−K). The factor per forced unmatched label cancels because 4z/(1+z)=1, leaving at most (4/√3)^n (9/16)^m (4/3)^t (2/3)^c. Relax T to all choices respecting only the matching edges. Each pair's three weighted options contribute 1+4/3+(2/3)(4/3)^2=95/27. Thus
```
Ψ ≤ [(4/√3)(95/48)^μ]^n.
```
For the dual ceiling, z^(−ceil(n/2))≤√3·z^(−n/2).

Use the second bound for μ≤7/64 and the first for μ≥7/64. The second is increasing and the first decreasing in μ. At 7/64, raise the first base to power 64 and the second to power 128 (to remove the square root). Their exact rational upper bounds are strictly below the corresponding powers of 24889/10000. This proves the stated deterministic O*(2.4889^n) bound.

## Verification and limits

Run `python3 linear-extensions-polyspace.py`. The reference implementation has no memoization in its algorithm under test; only the independent subset-DP oracle has a memo table. It checks all 1,100 labeled edge sets of forward DAGs through order five (not 1,100 nonisomorphic posets), 604 seeded or structured instances through order thirteen, 500 random optional-satellite profiles, and independent exact ideal enumeration on the exhaustive family. All arithmetic is integral. This is exact fixture validation, not performance benchmarking.

The [Lean companion](PolyspaceLinearExtensions.lean) checks the exact two exponential threshold comparisons and an integer factorial cancellation identity, using standard axioms only. The vector bijection, recurrence bound and total correctness are written mathematical arguments, not full Lean formalization. Gemini 4 Neon XHigh contributed the satellite-vector midpoint decomposition and weighted matching bounds in an interactive research pass; the proof and code were then checked independently. An independent audit sharpened the matching factor by propagating it down the recursion. The primary sources above were rechecked; direct live Google was unavailable. No first-in-literature claim.
