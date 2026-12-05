# Why shifted max-plus winner cuts do not supply the general split

Take the exact all-three shortest-support example in the sibling
ALL-THREE-SUPPORT.md. Let A and B partition the three labels into
nonempty groups, and choose any real shifts c_h. Classify a point
by the winning group in

    max_{a∈A}(z_a+c_a)  versus  max_{b∈B}(z_b+c_b),

with arbitrary tie assignment. This is a nonatomic piecewise
affine (max-plus) Voronoi group comparison, not a single affine
cut. Suppose both sides contain at least b old points.

Let cA=max_{a∈A} c_a, cB=max_{b∈B} c_b, and j=ceil(b/3)−1.
For a stage r point, the respective values belong to
[cA,cA+s_r] and [cB,cB+s_r]. As there are only 3j old points
at earlier stages r<j, both groups have at least one assigned
point at stage j or later. This forces |cA−cB|≤s_j, even if
one side's point lies on a tie. Fix a and b realizing cA,cB and
take the third label i as spectator. In the i-chain, the a,b
coordinates alternate (s_r,s_r/8) and (s_r/8,s_r), while the
third coordinate is zero. If a is geometrically large, the
A-value is cA+s_r and the B-value is at most cB+s_r/8; if b is
large, the symmetric estimates hold. For every r<j, (7/8)s_r>s_j.
Hence the winning group alternates strictly, even after the
shifts and any on-cut choices. At least max(0,ceil(b/3)−2)
distinct witness arcs cross. The graph's only disjoint tuple
uses these entire chains, and exact support recomputation does
not delete any arc.

As with affine cuts, L such comparisons with cells of at most
2N old points yield at least max(0,ceil(N/(3L))−2) crossing
arcs, by intersecting all majority sides. This rules out an
O(k) bound for a bounded number of such cuts even at k=3.
It does not rule out radial/valley splits: EXTREMAL-RADIAL.md
gives two independently checkable tests for a deterministic
radial sweep. Its canonical supplied-score valley test includes
this counterexample with fifteen explicit defects.
