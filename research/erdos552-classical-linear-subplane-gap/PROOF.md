# A linear score gap for classical subplane-sized deletions

Let S be a set of p²+p+1 points in the classical even orthogonal polarity plane PG(2,q). Its score is the edge count of its induced ordinary polarity graph minus the number of nonabsolute points of S. Write F_p=(p³+p)/2. For every fixed 0<ε<1/2 and all sufficiently large even p, if the score is at least F_p−(1/2−ε)p, then S is the entire point set of a polarity-invariant subplane of order p and has score exactly F_p. Consequently when q=2^m, the lack of an order-p field subplane (p not a power of 2, or p=2^a with a not dividing m) costs at least (1/2−ε)p in score. This strengthens the one-edge obstruction in [classical puncture rigidity](../erdos552-classical-puncture-rigidity/PROOF.md), at subplane-sized deletion.

## Few missing inner edges

Let B≤(1/2−ε)p be the deficit budget and let a be the number of outer absolutes in S. Write t=a−p−1. With the absolute loops included, put z_i=p+1−d_i for the incidence degrees d_i in S, Δ=Σz_i, and let U count the unordered pairs with no common polar line indexed by S. Pair counting and the outer absolute-line cross-pair bound give

    Σ z_i²+2U=(2p+1)Δ,
    U≥(p²−t)t+Δ−Σ_outer absolute z_i,
    Δ≤t+2B.

These are the [nested score identities](../erdos552-nested-punctured-subplane/PROOF.md) with no inner puncture. The first gives Δ≥0. If t>0, set K=(2p+1)(t+2B). If the outer nucleus belongs to S, its deficit is −t, so t²≤K≤3pt+3p². Otherwise the absolute rows have total degree at most |S| and their centered sum is at least (p+1)t. For t≥p, Cauchy and a≤3t give p²t/3≤K, forcing t≤18 for large p. In either case t≤4p. Using U≤K/2, Δ≥0, and |Σ_outer absolute z_i|≤√(aK)≤(a+K)/2 gives

    (p²−6p−3/2)t≤(4p+2)B+(p+1)/2.

Thus t≤2 for large p, and the ordinary graph on S has at least M_p−B−2 edges, where M_p=p(p+1)²/2. Apply [He–Ma–Yang, Theorem 3.1](https://arxiv.org/html/1912.00986#S3) with c=1−ε. It identifies our graph as a spanning subgraph of an order-p polarity graph H. We do not assume H orthogonal. At most D≤B+2 edges of H are missing, since Baer's absolute-point lower bound implies e(H)≤M_p. The exact polarity edge count also gives O(p) absolute points in H. From e(S)≤M_p and the score bound, a≥p+1−B.

An outer absolute vertex that is not an inner absolute lies in no triangle in the induced graph. On its inner polar line, the nonabsolute neighbors are paired into triangles by the polarity involution; the triangles are edge-disjoint except for the common apex. Thus at least p+1−2D inner absolute points lie on that polar line. The number of those lines is O_ε(1), by counting pairs of inner absolutes (each pair lies on only one line). So all but O_ε(1) outer absolutes are matched inner absolutes. Inner absolutes are pairwise nonadjacent, so each missing edge destroys the untouched status of at most one matched label. At least a−D−O_ε(1)≥2εp−O_ε(1) matched absolutes are untouched. Two of them have an inner common neighbor still present in the ordinary induced graph. In the outer polarity their only common neighbor is the nucleus ρ, so ρ lies in S. The line L=π_H(ρ) contains every outer absolute label; ρ is inner nonabsolute since it neighbors a matched absolute.

## The near-grid becomes an actual subplane

Use L and the outer absolute line A as the two lines at infinity. All images of inner affine points lie off A. Map inner lines to actual ambient polars of their indexing points. This map takes L to A and fails to carry at most 2D+|Abs(H)|=O(p) inner incidences to ambient incidences, counting loops separately. There are at least 2εp−O_ε(1) clean directions: these are the matched untouched absolute labels at infinity. Every line of each such parallel class maps to a line through its recorded point at infinity. By averaging, three distinct clean classes each have only O_ε(1) affine incidence errors.

Use the first two classes as coordinate axes. Their two lists of p distinct parallel lines give a p-by-p grid containing all but O_ε(1) inner affine images. In the third class one completely incident line avoids those few exceptional labels, so its p retained points identify the two coordinate lists up to an affine change. Normalize to a common set K containing 0 and slope one. There are p−O_ε(1) lines of the third class with all incidences correct and no exceptional labels; each yields a distinct translation preserving K. The additive stabilizer then has order dividing p and exceeding p/2, so equals p and K is an additive group.

Apart from O_ε(1) outer absolute directions, each of their inner parallel classes has a line with no failed incidence and no exceptional grid label: a class without such a line consumes p−O_ε(1) of the O(p) error budget. Each successful nonaxis direction contributes a distinct nonzero scalar preserving K. Together with zero the scalar subfield of K therefore has at least a−O_ε(1)>p/2 elements. Its order divides |K|=p, so it has order p and identifies the recovered grid with a scaled subfield grid. This constructs a classical subplane containing the correctly placed p²−O_ε(1) affine images.

For any label u≠ρ its indexed inner line has p affine points, at least p−D−1−O_ε(1) of which give actual incidences with correctly placed points of the subplane. Its actual polar is therefore a subplane line, determined by any two. The polar of ρ is the line at infinity A of the recovered subplane. Each u≠ρ is the intersection of the actual polar lines of two such neighbors; their indexing points are distinct. The nucleus is the intersection of two actual outer absolute polars. Thus all of S lies in the subplane, and cardinality and polarity closure prove the assertion.

## Nucleus punctures without the classical assumption

In the exact one-puncture equality family, suppose the omitted inner point is the nucleus. Then the inner restriction has no vertex adjacent to two of the retained inner absolutes. The outer and inner marks agree (as in the exact equality proof), so the outer nucleus is outside S. Adjoin it, with its actual outer absolute polar line: its incidences to the retained points are exactly those to the retained absolute points, and these are precisely the rows and columns missing in the full symmetric inner incidence table. This gives an actual invariant order-p subplane in any orthogonal outer plane, not only a classical one. The other nonclassical puncture types are not treated.

Run node replay.js and compare REPLAY.log. The controls verify the scalar inequality, field-grid recovery from 200 incidence-corrupted fixtures, and the score loss p−1 in two finite examples obtained by replacing an inner absolute with an outside absolute. These controls are separate from the analytical proof. The geometry is not formalized in Lean.
