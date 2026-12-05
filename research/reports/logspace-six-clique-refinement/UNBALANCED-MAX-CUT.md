# Exact Max Cut in O(1.988^N) time and polynomial space

**Written proof; not Lean-verified or independently reviewed, no priority claim.** On an unweighted N-vertex graph, compute an exact maximum cut deterministically in O(1.988^N) time and polynomial workspace. The key is to give the four roles touched by the equalities larger assignment blocks than the other two. This crosses the O(1.99^N) polynomial-space target identified in the footnote to [Ameli, Mohrin and Nederlof, Corollary 2](https://arxiv.org/html/2611.24750v1#S1.SS3); their equal-size reduction and logarithmic-space counting algorithm give O(1.994^N).

## Unequal-part counting

Consider a six-partite graph with role domains a,b,c,d each of size M=q^t (q=2^11), and e,f of sizes E,F. Adjacency is read-only and queried on demand. Count tuples with a vertex from each prescribed role. Use exactly the same equality decomposition as the [six-clique reference](https://arxiv.org/html/2611.24750v1#S3) on copies of a,b,c,d. Every string position labels assignments within the respective domain, so the coset-style swaps act only on strings, not on role identities. Each edge test still uses the two prescribed role domains.

For each swap set S, let s_1,s_2 be its cardinalities in the two t-character halves and s=s_1+s_2. The [separated-halves bound](PROOF.md) on factored evaluation now costs
```
soft-O(E M⁴ + EF M⁴ · 2^(s−t)(2^(−s_1)+2^(−s_2))).
```
Indeed the left factor runs for each e, not each f. It costs 2^(2t−s) per contracted string choice. The two right sums run for each (e,f) at costs 2^(t−s_1), 2^(t−s_2), with at most M⁴2^(s−2t) contracted string choices.

The direct evaluation now costs
```
soft-O(F M⁴ 2^(2t−s) + EF M⁴ q^(−s)).
```
In the direct formula the outside tuples are (a,b,c',d',f). The summed support over the four strings is at most M⁴2^(2t−s) for each f, which is the first term. Only the at most M⁴q^(−s) potentially supported outer four-string tuples per f require a scan over all E choices of e, giving the second term. The f-domain may differ from e; neither enters the character equalities.

Choose the evaluation method by the smaller second term. Its first term is bounded by the sum of the two first terms above. Sum over all S. The left first term now sums to E M⁴4^t (it is independent of s). The direct first term sums to F M⁴9^t as before. Using the exact certificate in the [six-clique refinement](PROOF.md) for the summed smaller second term yields time
```
soft-O(E M⁴4^t + F M⁴9^t + EF M⁴ 2^(−0.4378 t)).
```
All enumerators and accumulated integer weights still use O(log(M+E+F)) bits when adjacency queries themselves use that workspace; for an implicit Max Cut reduction add the space used by its query routine. A polylogarithmic factor is harmless here. There are no stored lists of assignments or an explicit adjacency matrix.

## Cut reduction with four wide and two narrow parts

Partition the original N vertices into four blocks of size 11t, one of size 4t, and one of size 3t, where t=floor(N/51). Put at most 50 leftover vertices in the e block; they change bounds by a constant factor only. Each partite vertex is a bit assignment to its block. For each pair of blocks, the weight of an assignment pair is the number of original crossing edges between those blocks. Also assign each block's internal crossing edges to one fixed incident block pair, adding its internal value to that pair. Thus every original edge contributes to exactly one of the 15 pair weights. All weights are integers between zero and O(N²), and each can be evaluated from two assignments and the original graph in polynomial time and space.

Enumerate all polynomially many 15-tuples of pair weights. For each, the associated implicit unweighted partite graph declares an edge exactly when its pair has the prescribed weight. The tuple is feasible if and only if the role-ordered six-clique count is positive. The maximum sum of a feasible tuple is precisely the original Max Cut optimum. To recover a cut rather than only its value, keep a feasible maximizing tuple, then fix assignment bits one at a time, rechecking feasibility with incompatible assignments isolated from their incident pairs. This uses only polynomially many additional calls, the same domain bounds, and polynomial workspace.

In the unequal-part estimate, E=2^(4t+O(1)), F=2^(3t), M=2^(11t). The two preliminary terms relative to EF M⁴ cost 4^t/F≤2^(−t) and 9^t/E≤(9/16)^t. Both are smaller than 2^(−0.4378 t): for the latter use 9/16<1/sqrt(2), since 81/256<1/2. All terms therefore cost at most poly(N) 2^((51−0.4378)t), including polynomially many on-demand query calls and the weight-tuple enumeration. With N=51t+O(1), the exponential base is at most 2^(505622/510000). The strict inequality below absorbs all polynomial factors:
```js
if (19882n**510000n <= 10000n**510000n * 2n**505622n)
  throw Error("Max Cut base not below 1.9882");
```
This is a comparison in the polynomial-workspace model. It does not claim to improve known exponential-space algorithms, and does not provide a weighted Max Cut result with arbitrary large weight bit lengths.

## Tighten the rounding to 1.988

The simpler 51-way proportions above already cross 1.99. A slightly more economical integer split gives the stated 1.988 base. Let t=8u, with u=floor(N/401). Use four 88u-bit blocks, one 29u-bit e block, and one 20u-bit f block. Put the at most 400 leftovers into e. Now 4^t/F=2^(−4u), and 9^t/E≤2^(−3.6u) because 9^40<2^127. Both savings exceed 0.4378t=3.5024u. The same main term costs poly(N) 2^((401−3.5024)u). Round its exponent per original vertex upward to 0.9913, still strictly below log₂(1.988):
```js
if (9n**40n >= 2n**127n) throw Error("e block");
if (40000n <= 35024n || 36000n <= 35024n) throw Error("outer terms");
if (3974976n >= 9913n*401n) throw Error("partition exponent");
if (1988n**10000n <= 1000n**10000n * 2n**9913n) throw Error("base");
```
All comparisons are exact integers. The strict slack again absorbs the polynomial factors. Taking u=0 only affects bounded N and can be handled by brute force.
