# Faster exact six-clique counting in logarithmic workspace

**Written algorithmic result; no Lean verification, implementation benchmark, independent review or priority claim.** Given read-only random access to the adjacency matrix of a simple graph on n vertices, its six-cliques can be counted exactly in deterministic O(n^5.9603) time using O(log n) workspace. This refines the O(n^5.97) bound of [Ameli, Mohrin and Nederlof, arXiv:2611.24750v1](https://arxiv.org/html/2611.24750v1) in the same model. This is not a claim about unrestricted-space counting, where faster bounds already exist. Their [Max Cut reduction](https://arxiv.org/html/2611.24750v1#S1.SS3) correspondingly gives O(1.991^N) time and polynomial workspace for unweighted N-vertex Max Cut, still above the 1.99 target.

## Keep the two halves of the equality gadget separate

Use the paper's exact equality decomposition and direct evaluation unchanged. Label each vertex by a t-character string over a fixed alphabet q and use two concatenated vertex pairs, so the decomposition indexes subsets S of [2t]. Let s_1,s_2 be the cardinalities in each length-t half and s=s_1+s_2. Put n'=q^t, adding implicit isolated vertices if needed; q is fixed and n'≤q n. Write n below for that padded size.

In the factored evaluation, the left factor per fixed e and contracted string labels costs soft-O(2^(2t−s)). The right factor for each f is the product of two separately evaluated sums. The first has at most 2^(t−s_1) nonzero choices and the second at most 2^(t−s_2): every swapped position in its own half is already fixed and only the unswapped positions have two options. The time to evaluate them is their sum, not their product. The number of index-label choices is at most q^(4t) 2^(s−2t)=n⁴2^(s−2t). Thus the factored evaluation per S costs at most
```
soft-O(n⁵ + n⁶ 2^(s−t) [2^(−s_1)+2^(−s_2)]).
```
This retains the dependence on each half which is lost by bounding both inner sums by 2^t.

The direct evaluation remains soft-O(n⁵2^(2t−s)+n⁶ q^(−s)) from the cited paper. Choose between the two by comparing their displayed second terms; either first term is bounded by soft-O(n⁵2^(2t−s)). One can compare the second terms by exact integers in O(log n) bits. Sum the first terms over subsets for a bound soft-O(n⁵ 9^t).

## A weighted geometric mean gives the exponent

Set alpha=9/16 and q=2048=2^11. For positive A,B, min(A,B)≤A^alpha B^(1−alpha). Also (x+y)^alpha≤x^alpha+y^alpha for nonnegative x,y. Apply these with A=2^(s−t)(2^(−s_1)+2^(−s_2)) and B=q^(−s). Summing over the two halves by the binomial theorem gives
```
Σ_S min(A,B)
 ≤ 2 [ 2^(−alpha) (1+q^(alpha−1)) (1+2^alpha q^(alpha−1)) ]^t.
```
In detail, the term retaining 2^(−alpha s_1) cancels the 2^(alpha s_1) in A^alpha on the first half, leaving the binomial base 1+q^(alpha−1). The other half retains both factors; the term retaining s_2 is symmetric.

The bracket is smaller than 2^(−0.4378)=q^(−0.0398). Here is an exact integer certificate, not a floating point estimate:
```js
const m=1000000n;
if (35588n**16n * 2n**77n <= m**16n) throw Error("q term");
if (52557n**16n * 2n**68n <= m**16n) throw Error("second q term");
if ((1035588n*1052557n)**10000n >= 2n**1247n*(m*m)**10000n)
  throw Error("exponent bound");
if (1991n**60000n <= 1000n**60000n*2n**59603n)
  throw Error("Max Cut base");
```
The first two inequalities upper-bound the two terms q^(alpha−1)=2^(−77/16) and 2^alpha q^(alpha−1)=2^(−68/16). The third shows their two binomial bases have product below 2^0.1247; 0.1247−9/16=−0.4378. Thus the total is soft-O(n^5.9602). The n⁵9^t term is smaller, and the slack to 5.9603 absorbs the polylogarithmic factors. The original counter-based enumerators, finite signed intermediate sums, and constant-depth loop nesting still use O(log n) bits; no matrix products or cached tables were introduced.

For Max Cut the same polynomial-factor reduction uses six-clique counts on at most O(2^(N/6)) vertices with adjacency tested on demand. Its polynomial overhead is absorbed by the strict base bound in the last integer certificate: 2^(5.9603/6) < 1.991. No result is claimed for weighted Max Cut or the open logarithmic-space polynomial saving on k=3,4,5.
