# Three-list affine and cyclotomic phase obstructions

These local deletion obstructions apply in any graph if the stated
literal cycle families are present and all other edges on those cycles
are kept fixed. The examples use lengths 4, 8, 16 and 32. We do not
assert that every cubic graph contains such a local configuration.

## Complete affine phase lines

Let \(p\) be prime and let three disjoint lists of editable edges be
\(A_i,B_j,C_k\), indexed by \(\mathbb F_p\). Suppose that for each
\((t,x)\in\mathbb F_p^2\) there is a target cycle whose editable edges
are exactly
\[
 A_t,\quad B_{t+x},\quad C_{t+\alpha x+\beta},\qquad
 \alpha\notin\{0,1\}.
\]
Let \(X,Y,Z\) be the respective surviving index sets.
All listed cycles are hit exactly when
\[
 ((1-\alpha)X+\alpha Y+\beta)\cap Z=\varnothing.
\]
Substitute \(t=u\), \(x=v-u\) for surviving labels \(u,v\).
If no entire list was deleted, all three sets are nonempty, so
Cauchy–Davenport gives \(|X|+|Y|-1\le p-|Z|\). Thus at least
\(2p-1\) edges must be deleted unless a full list was deleted.
The abstract bound is sharp: keep one index each from \(X,Y\)
and all except the forced index from \(Z\).

For completeness, if \(|X|+|Y|>p\), every translate of \(-Y\)
meets \(X\). Otherwise, if the sumset has size at most
\(|X|+|Y|-2\), extend it to a set \(T\) of that size. In
\(\prod_{t\in T}(x+y-t)\) the coefficient of
\(x^{|X|-1}y^{|Y|-1}\) is a nonzero binomial coefficient modulo
\(p\). By univariate Lagrange interpolation in each coordinate
and the total degree bound, the coefficient is also the sum of
the values over \(X\times Y\) weighted by the reciprocals of
the products of within-set differences. These values all vanish.

For a collection of patches on the same edge lists, remove the
triples that meet entirely deleted lists. A fractional matching
of total weight \(w\) on the remaining triple hypergraph gives
at least \((2p-1)w\) additional deletions, besides \(p\) per
entirely deleted list. Sum the patch inequalities using the
fractional matching weights, which sum to at most one at any list.

## Fewer rows: a cyclotomic rank test

For \(m\) editable lists of size \(p\), a phase row
\(s=(s_1,\ldots,s_m)\) gives \(p\) literal cycles using edge
\(t+s_j\) from list \(j\), one cycle for each index \(t\).
If there are exactly \(p\) deletions in total on these lists,
covering all \(p\) cycles of a row must partition its index set.
Let \(D_j\) be the set of deleted labels in list \(j\), and
let \(\zeta\) be a primitive \(p\)-th root of unity. Summing the
partition with weight \(\zeta^t\) gives
\[
 \sum_j \zeta^{-s_j}\sum_{d\in D_j}\zeta^d=0
\]
for each row. If the matrix with entries \(\zeta^{-s_j}\)
has full column rank, its kernel is zero, so each subset
polynomial vanishes at \(\zeta\). Its degree is at most \(p-1\)
and all coefficients belong to \(\{0,1\}\), so by the cyclotomic
minimal polynomial it is either zero or
\(1+X+\cdots+X^{p-1}\). Therefore one list is fully deleted, or
the budget must be at least \(p+1\). Fewer than \(p\) deletions
could not hit even one complete row.

For example the \(m\) rows \(s_{rj}=b_j+r a_j\), \(0\le r<m\),
with distinct slopes \(a_j\), form a Vandermonde matrix up to
nonzero column factors. For a square phase submatrix, compute
the determinant's folded coefficients by signed permutation
sums modulo \(p\). If \(m\ge2\), they sum to zero (evaluate at 1).
A nonzero folded polynomial therefore cannot be a multiple
of \(1+X+\cdots+X^{p-1}\), and certifies full rank.

## Replays and scope

The source replay checks 199 full affine lines and 9,751
literal cycles in the gain-five 238-vertex starter. This is a
candidate census, not exhaustive over all orbit triples.
An independent mask enumeration checks the sharp abstract
threshold 13 for the parameter types present. A separate
three-row example on orbit triples
\((5,15,4),(7,17,0),(8,26,2)\) has nonzero folded determinant
and no nonsaturated seven-deletion cover. Any pair of its rows
still admits such a cover. A separate expanded-path scan finds
no binary rainbow target phase on any pair of its three lists.

Run `bash replay_affine_lines.sh` alongside the previously
published `shape_replay.py`. The optional `full_phase_line.cpp`
scanner reads triples of compatible shifted orbits and its output
is not trusted by the replay. Neither the local theorem nor its
examples resolve Erdős–Gyárfás. No Lean proof is claimed.
