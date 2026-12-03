# Exact equality cases for the three-list affine obstruction

In a complete local three-list affine phase pattern over \(\mathbb
F_p\), assume no whole list was deleted and exactly \(2p-1\)
edges were deleted. Write \(A=(1-\alpha)X\), \(B=\alpha Y\), and
\(C=Z-\beta\) for the normalized nonempty surviving sets. Then
\[
 |A|+|B|+|C|=p+1,\qquad (A+B)\cap C=\varnothing.
\]
The elementary bound for this pattern is sharp; below we classify
every way to attain equality. These consequences apply conditionally
to the literal cycle families from [the affine patch theorem](../AFFINE-PHASE-LINES.md),
not to arbitrary cubic graphs that need not contain the patch.

If one survivor list is a singleton, the other two are complementary
after the appropriate translation (and negation if the singleton is
the target list). Equivalently the three nonempty sets \(A,B,-C\)
have no triple summing to zero and any one of the singleton elements
determines the translate between the other two. Both remaining sets
may have arbitrary shape subject to complementarity.

If every survivor list has size at least two, equality in
Cauchy–Davenport forces \(C=\mathbb F_p\setminus(A+B)\) and
\(|A+B|=|A|+|B|-1\le p-2\).
[Vosper's theorem](https://doi.org/10.1112/jlms/s1-31.2.200)
then gives arithmetic progressions \(A,B\) of the same nonzero
difference. Their sum is a progression of length \(|A|+|B|-1\),
and its complement is also a progression of that difference.
Conversely any such pair of progressions, with the complementary
third set, attains equality.

For odd prime \(p\), the number of ordered normalized equality
triples with at least one singleton is \(3p(2^p-2)-3p^2\).
There are \(p\) choices for the specified singleton, an arbitrary
nonempty proper set for either remaining specified list, and the
last is determined. Subtract the three pairwise intersections
of size \(p^2\); all three cannot be singletons. For all sizes
at least two, there are \(\binom{p-3}{2}\) ordered size triples
when \(p\ge5\) and none for \(p=3\). For each size triple,
the common difference up to sign is determined by either set,
and each progression has \(p\) translates. Thus the number is
\(p^2(p-1)\binom{p-3}{2}/2\). To see uniqueness of difference up
to sign for an interval of length \(k\in[2,p-2]\), its intersection
with its translate by \(d\) has size \(k-\min(d,p-d,k,p-k)\),
where \(d\) is represented in \(\{0,\ldots,p-1\}\). The size is
\(k-1\) exactly for the two unit steps. Normalizing to the claimed
progression direction proves the assertion.

The exact replay enumerates all equality triples for primes 3, 5, 7,
and 11, verifying classifications and counts without invoking
Vosper computationally. For the seven-sheet examples this leaves
3,381 possible normalized masks at the sharp 13-removal boundary.
No global Erdős–Gyárfás result or Lean proof is claimed.
