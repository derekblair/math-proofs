# Two equal alphabets: sharp failure of the diagonal test, and a faster exact decision

This note specializes the neighboring one-survivor spectral Hall criterion to two independent coordinates with the same alphabet size q. It concerns perfect discrimination in the ideal pure-phase model, equivalently the geometric mixture problem below. It is not a cryptosystem or a claim about deployed security.

Let A_i and B_i be the masses of the i largest atoms of the two laws, with A_0=B_0=0 and A_q=B_q=1. The following hold.

* All equal-cardinality tests A_m B_m ≤ m/q suffice if q≤3, and also for identical laws at every q.
* For every q≥4, there are positive rational product laws passing all equal-cardinality tests with equality but failing perfect discrimination.
* For arbitrary equal-size input laws, the full decision and a candidate mixture weight can be computed in O(q log q) exact rational operations including sorting, rather than checking q² rectangles. The operation sizes are polynomial in the input bit length. This does not output the individual flow or quantum measurement.

## Exact intervals

Write the product matrix as nonnegative W1 + W2. Part W1 must have constant row sums a, and W2 constant column sums b, with a+b=1/q. Thus qa and qb are their total masses. If these conditions hold, a rectangle of sizes i,j has mass ≤ ia+jb. Conversely, construct the transportation graph with rows supplying a each, columns able to absorb B's individual atom probabilities minus b, and edge capacities equal to the product atom masses. The cut with row set I and column set J on the supply side requires
`|I| a ≤ P(I × Jᶜ) + B(J) − |J| b`.
This is the rectangle bound for Iᶜ × Jᶜ after using a+b=1/q and the product's full column sums (equivalently construct the bipartite graph assigning each atom to its row or column, and take the complement of a Hall inequality). Negative column absorption is already ruled out by rectangle conditions with i=q and j=q−1. Max-flow/min-cut now gives W1 with the required row sums; W2 is the residual. For each size pair, sorted prefixes maximize the mass. Therefore a exists precisely when all diagonal tests hold and
`L(A,B)+L(B,A) ≤ 1/q`, where
`L(A,B)=max(0, max_{i>j≥1} (A_i B_j−j/q)/(i−j))`.
Taking a=L(A,B), b=1/q−a works in the feasible case. The j=0 tests reduce to a,b≥0.

## The sharp boundary

For identical laws, a=b=1/(2q) works by A_i A_j≤√(ij)/q≤(i+j)/(2q). For q=1 the assertion is trivial. For q=2 write A_1=x and B_1=y. The only remaining lower bounds are y−1/2 and x−1/2. They have sum ≤1/2 because xy≤1/2 and the convex function x+1/(2x) is ≤3/2 on 1/2≤x≤1.

For q=3 write A_1=x, A_2=z, B_1=y, B_2=w. We have 1+x≤2z and 1+y≤2w by sorted increments. The three bounds in L(A,B) are zy−1/3, (y−1/3)/2, w−2/3; in L(B,A) they are xw−1/3, (x−1/3)/2, z−2/3. The last bound on each side is nonnegative, so it suffices to check the nine sums. Up to transposition, the six inequalities after clearing small denominators are:

1. zy+xw ≤1, because zy+xw=xy+zw−(z−x)(w−y)≤1.
2. x+y ≤4/3, by xy≤1/3 and convexity of x+1/(3x) on [1/3,1].
3. z+w ≤5/3, by zw≤2/3 and convexity of z+2/(3z) on [2/3,1].
4. (1+y)z ≤4/3, since (1+y)z≤2wz.
5. x+2w ≤7/3, since x≤2z−1≤4/(3w)−1, and 4/(3w)+2w−1 is convex with value 7/3 at both endpoints of [2/3,1].
6. x+2zy ≤5/3, since x≤1/(3y), z≤2/(3w)≤4/(3(1+y)), and 1/(3y)+8y/(3(1+y)) has value 5/3 at both endpoints of [1/3,1]. The function is convex there: its second derivative is 2/(3y³)−16/(3(1+y)³)≥0 as 1+y≥2y.

For every integer q≥4, take A_0=B_0=0 and for 1≤i≤q take
`A_i = i(q+1)/(q(i+1)),   B_i = (i+1)/(q+1).`
These are valid cumulative spectra: A's first atom is (q+1)/(2q), and its later increments are (q+1)/(q i(i+1)); B's first atom is 2/(q+1) and every later one is 1/(q+1). All are positive and nonincreasing. Every diagonal constraint is saturated. But rectangle (2,1) requires a≥1/(3q), while (q−1,q) requires a≤1/q², impossible for q>3. A smaller-integer q=4 fixture has spectra (9,3,2,1)/15 and (6,3,3,3)/15; rectangles (2,1) and (3,4) force a≥7/100 and a≤1/15.

## Subquadratic exact decision

Fix j≥1 in L(A,B), set N_i=A_i B_j−j/q for i>j and d_i=N_{i+1}−N_i. Since A has sorted nonincreasing increments, d_i is nonincreasing. The sign of the change in N_i/(i−j) on stepping from i to i+1 is the sign of H_i=(i−j)d_i−N_i. The next sign numerator satisfies H_{i+1}−H_i=(i+1−j)(d_{i+1}−d_i)≤0. Binary search for the first nonpositive H_i gives a maximizer; if none exists take i=q. This also handles plateaus and negative maxima; if j=q−1 the only candidate is already i=q. Repeat for the swapped inputs and check the q diagonal inequalities. Prefix rationals have denominator bit lengths bounded by the sum of input denominator bit lengths; multiplication and division by an index preserve polynomial arithmetic bit complexity.

## Verification and limitations

The Lean file checks the ratio sign step, the diagonal counterfamily identity, conflicting general scalar bounds, the nine ternary interval inequalities, and the rational four-symbol fixture. The written proof supplies the transportation reduction, extremal spectrum arguments and small-alphabet classification. The full statement is not formalized in Lean. The Python replay compares accelerated and literal decisions with an independent integer atom-to-row/column flow criterion, exercises the all-q counterfamily, and checks small alphabets. No priority claim: targeted index searches did not surface this particular formulation, and direct Google results were not available in the research environment. Classical background: [Ford and Fulkerson, 1956](https://doi.org/10.4153/CJM-1956-045-5).
