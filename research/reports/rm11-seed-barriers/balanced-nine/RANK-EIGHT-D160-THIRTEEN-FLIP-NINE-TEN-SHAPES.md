# Ten-site sides have full affine rank in the thirteen-flip branch

**Audit correction (Dec 4):** The earlier opposite-mean replay used the wrong opposite centered weight for a total other than fifteen flips. The correct sum of the two centered weights is `128 + totalFlips − 3p`. Affected mean-based exclusions below have been withdrawn pending corrected replay. Local tests, correlation-only exclusions, and the affine-code arguments do not use that mistaken energy input. The fifteen-flip calculations are unchanged.

At half-distance 160 in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), thirteen flips [force a nine- or ten-site side with at most one collapsed pair](RANK-EIGHT-D160-THIRTEEN-FLIP-SIZE8-EXCLUDED.md). This is a partial exact result, not a Lean proof.

## The ten-site rank constraint

No direction has a side with at most eight of the 27 spectral sites, so every nonconstant character on the sites has imbalance at most 9. Fix a split into ten and seventeen sites. On any nonconstant character restricted to the parallel hyperplanes, let u and v be its character sums on the two sides. The two extensions have sums u+v and u−v. Thus |u|+|v|≤9. The side with seventeen sites gives odd v and hence |v|≥1. If the ten-site side failed to span its seven-dimensional affine hyperplane, some nonconstant character on that hyperplane would be constant on its ten sites, giving |u|=10. This proves full rank.

If there is no nine-site side either, replace the cap 9 by 7. No nonconstant character can then split the ten-site side one versus nine, which would give |u|=8. Equivalently, none of the ten columns of its two-dimensional affine relation matrix is zero: a zero column is a point whose deletion drops affine rank, and then a linear-affine form in the hyperplane separates that point from the other nine. Each relation has even weight, so the three nonzero column multiplicities have equal parity. Their total is even, so all are even. The relation space has dimension two and each nonzero relation has weight at least four (the sites are distinct). The only sorted multiplicities are (0,4,6), (2,2,6), and (2,4,4). The replay below also allows zero columns, so it does not assume away a nine-site side elsewhere.

## A deficient nine-site side forces a three-direction split

For a 9/18 split, the same two-extension inequality has cap 9. Let L be the span of the differences of the nine sites, inside the seven-dimensional hyperplane. Each nonzero character on the quotient by L is constant on the nine-site affine span, so its absolute left sum is 9 and its right sum must be zero. Fourier inversion on that quotient makes the right-side occupancies all equal. In particular 2^(7−dim L) divides 18. Thus every nine-site side has affine rank at least six.

If the rank is exactly six, the nine sites lie in one affine codimension-two coset, the parallel coset on the same side is empty, and the other eighteen sites split 9+9 across the other two cosets. Each of the three nonzero directions in the annihilator of L consequently gives a 9/18 split, with the same nine sites on the small side. This is a constraint on the spectral sites; by itself it does not imply that each of those three directions has at most one collapsed flip pair.

## Signed templates and exact screens

Normalize an affine basis of eight sites to 0 and the seven unit vectors, with positive signs. Up to affine maps and multiplication by a sign character, the relation's column multiset and sign syndrome suffice. The verifier constructs the invertible affine map and sign character for every discarded raw template, checking every point and sign. It leaves six signed classes at size nine and 27 at size ten.

Let a be the centered spatial inverse, A its Walsh sum, f the signed correction row, T its Walsh sum, and k its support size. In the scalar predicate 2A−6T belongs to a signed copy of {12,−4,−20,−36}; therefore A−3T is 2 modulo four. Comparing each frequency with zero forces the two support XORs to agree. The sign of a scalar value is determined by its residue modulo 16. For the prescribed affine parity of the negative count n(y), the sign bit differs from the baseline bit by binom(n(y),2) modulo two. The latter is a quadratic polynomial because n(y) is a sum of affine bits. A nonquadratic baseline is therefore impossible. Also require the exact moments sum T²=128k, sum T=128f(0), and interval feasibility of sum AT=128(k−j) with j≤1 paired corrections. The first two moments are checked jointly with an integer bitset dynamic program.

The screen leaves 17 necessary size-nine template/count entries and 130 size-ten entries. No full-rank size-nine entry has fewer than six corrections. No size-ten entry has fewer than two. None of the retained entries is claimed realizable.

## What is still verified

The geometry, exact signed template counts and the scalar/moment screens above are unchanged. The local exclusions through six corrections on nine-site sides also remain verified. The subsequent nine- and ten-site exclusions relying on an opposite mean replay are withdrawn until they are rerun with the corrected opposite energy. The prior eight-site exclusion and the existence of a nine- or ten-site direction with at most one pair are unchanged.

```bash
cd exploratory
python3 rank-eight-d160-w13-full-nine-ten-screen.py 9 10
```
