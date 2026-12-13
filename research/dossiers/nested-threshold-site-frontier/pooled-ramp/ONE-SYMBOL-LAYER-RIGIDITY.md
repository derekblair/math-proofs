# A scalar obstruction for the simplest layered dual family

The [two-symbol layered dual](TWO-SYMBOL-LAYERED-DUAL.md) meets both outage and disclosure policies on the 151-position layout. A tempting scalar replacement is to store one primal symbol P(x)+a_i A(x) at each slot, with a degree-38 high polynomial P, a degree-8 mask A, four distinct domain tags a_i, distinct nonzero physical points x, and primal secret P(0). Its dual has the desired low/high physical syndrome projections. **It cannot meet the privacy policy on the stated topology, for any choice of distinct field labels or field characteristic.** This is an impossibility for that precise template, not for all ideal scalar secret-sharing codes.

Only the actual one-domain-plus-63-site exposure alternative is needed to exclude this scalar template. By linear duality the primal must recover P(0) after any one domain and any 63 physical positions are removed. Number domains 0,1,2,3 with initial singleton counts (27,27,27,28) and double-site overlaps (4,4,3,4,3,3) on pairs 01,02,03,12,13,23. After removing domain g, call a site singly observed if exactly one surviving slot remains there; this includes doubles involving the removed domain. Let X_g be that singly observed site set. The domains 0,1,2 have triple-survivor union 103 when removed and |X_g|=93. Domain 3 has triple-survivor union 102 when removed and |X_3|=90. (For a high domain, its overlaps to the others total 11, leaving ten surviving multislot sites. For domain 3 the analogous counts are nine and twelve.)

For any subset of 39 sites in X_3, or any subset of 40 sites in X_g for g in {0,1,2}, there is an allowed mask retaining exactly those sites: erase all other sites in the appropriate surviving union, totaling 63. On X_g define w(x) equal to the single surviving domain tag. Let V be evaluations on X_g of polynomials of degree ≤38, a space of dimension 39. The linear observations of P,A have row vectors
```
(1,x,…,x^38, w(x),xw(x),…,x^8 w(x)).
```

## Global rigidity from every local recovery mask

If a nonzero linear functional belongs to the span of every k-subset of a row family, its total row rank is at most k. Otherwise choose k+1 independent rows; the intersection of their k-row spans (omit one row at a time) is zero. Applied to the P(0) functional, this forces:
- on X_3, all nine vectors w,xw,…,x^8w lie in V;
- on each other X_g, the span of those nine vectors modulo V has dimension at most one.

On X_3, w is a polynomial Q_3 of degree ≤38. The vector x^8w also lies in V, so degree comparison on at least 90 labels (more than 46) forces deg Q_3≤30.

On any X_g with g≠3, classify a tag vector whose span of nuisance powers modulo V has dimension at most one. If it admits a polynomial representative Q_g of degree ≤45, then the powers x^jQ_g have degrees ≤53, below the number of observations. If deg Q_g≥32, at least two powers have distinct degrees above 38 (using j=7,8), so their quotient classes are independent. Hence the representative must have degree ≤31.

Otherwise w has no representative of degree ≤45 and in particular w is nonzero modulo V. The quotient-rank condition yields a field scalar β with (x−β)w equal to some polynomial R_g of degree ≤38 on all of X_g. For j=0,…,7, x^jR_g lies in the span of the nuisance classes modulo V. If one projective class were nonzero, it would be a nonzero multiple of the class of w, giving a representative for w of degree ≤45, a contradiction. Thus all those powers lie in V. Comparing x^7R_g with its representative in V at 93 labels forces deg R_g≤31. In this case w agrees with R_g/(X−β) at all but the possible single point x=β.

For every g in {0,1,2}, its X_g and X_3 contain the original singleton sites of the two domains other than g and 3, at least 54 different shared points. Their tags agree there. Since degrees are ≤31 in the polynomial case or ≤31/1 in the rational case, comparison with Q_3 forces the rational function to equal Q_3 identically (cross-multiply, roots exceed degree). Consequently on all of X_g, tags agree with Q_3 except possibly at one evaluation point.

Take the four physical double sites shared by domains 0 and 1. They belong to X_0 with tag a_1 and to X_1 with tag a_0. At least two of those sites avoid the possible exceptional point of both profiles. There Q_3 would take both distinct tag values. This contradiction proves the scalar-template impossibility.

## Scope

The argument allows arbitrary actual field labels, not just generic choices. It does not exclude additional masking polynomials or changing the share direction by site, vector secrets, nonlinear codes, other 151-slot geometries, or ideal schemes realizing the same access constraints by unrelated constructions. A two-symbol optima claim over all schemata would require a different argument. No Lean or independent review.
