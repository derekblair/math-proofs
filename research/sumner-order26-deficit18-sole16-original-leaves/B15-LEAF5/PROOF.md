# Order15, original leaf count≤5, actual capacity26

For ≤4 original leaves the integral weighted Dross–Havet bound
floor(3(15+ell)/2)−3 is ≤25 (ordinary path and three-leaf cases
also suffice). For ell=5, the same weighted theorem as in the
bundled B16/26 four-leaf proof gives n+ell−1+floor((n+ell−2−W)/2).
Here this is 19+floor((18−W)/2). For every nonantidirected
orientation W≥3: if longest directed path length≥3 this is
immediate; otherwise its first vertex is a source, and either
its first upward edge has weight2 or it is a leaf whose J is≥1.
Thus the capacity is at most 26.

For the remaining antidirected case the two exact root charges
sum to n+ell−4=16 (the derivation 2(n−1)−3s+ell_s and its reversal
is in the parallel B16 proof). Unless both are8, min≤7 gives
19+7=26. Equality requires ell_s=3s−20, so (s,ell_s)=(7,1)
or (8,4); these cases are global reversals. Underlying source
rooted enumeration gives exactly 616 five-leaf unsigned trees,
of which 109 pass this bipartition condition. Each remaining
actual signed tree checks at host26 using only proper capacities,
witness widths 4,5,6 respectively 97,6,6, total 1,138 exact
model checks. No unresolved type. This does not assume any
order15 top capacity, other leaf regime, or Lean proof.
