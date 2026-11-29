# Rank-two lines and the two large planes in a height-six counterexample

Let F be a nonempty union-closed family of nonempty sets on n points with inclusion height at most six, and suppose all its singleton deletions are present. Let G={U−A:A∈F} be its intersection-closed complement family. The rank of a member is the maximum number of strict inclusions from ∅ to it. Thus G has rank at most five. Write L for the number of rank-two closed sets and K≥2 for an upper bound on their size. If F has no strict-majority element, then for each fixed K,

    L ≤ (27/1024)n² + O_K(n^{3/2}).

For example, if n≥100,000, every rank-two closed set has size at most six and at least 90% of pairs have a rank-two closure, then F has a strict-majority element. This includes the case where every pair generates such a closure, even if no exact two-element deletion is present. This is a conditional reduction within the all-singleton-deletions branch. The unrestricted height-six problem remains open.

## Shallow members and a lower bound

Every rank-two closed set is a line: its proper closed subsets are ∅ and singletons. Two distinct lines intersect in at most one point, and every pair in a line has that line as its closure. This follows by intersecting closed sets and using the known singletons to see that a closed subset of size at least two has rank at least two. Thus lines pack pairs, and each point is in at most n−1 lines. Recent local trace results also use these facts. [Height-five line prototype, §3](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

Write |G|=2t, with t a half-integer if needed. Assuming no strict majority in F, every coordinate belongs to at least t members of G. Among S=1+n+L shallow members of G, namely ∅, the singletons and the lines, any coordinate belongs to at most n, so t≥S−n=L+1. Also the total cardinality of shallow members is at most n+2 binom(n,2)=n², by the disjoint pair budgets of the lines. Put A=L−n+1, y=t−L−1 and D=2t−S=A+2y. The asymptotic assertion is immediate if L<n^{3/2}, and the finite example has A>0 automatically. Otherwise A>0, y≥0, and deep members have mean size at least a=n(A+y)/D≥n/2.

A triple is active if it is not wholly inside a line. A four-set is active if it contains an active triple. An inactive four-set lies entirely on one line. In fact, if two of the four triples are on lines they share a pair, so the two lines are the same and contain all four points. Thus an active four-set has at least three active triples. The number Q0 of inactive four-sets is exactly ∑_lines binom(|line|,4) and is at most binom(n,2)(K−2)(K−3)_+/12 by the pair budget.

Write M for the number of incidences of active four-sets in deep G-members. Jensen for the continuous extension of binom(z,4), zero up to 3 then the falling-factorial polynomial, gives for n≥7

    M ≥ (D n⁴/24) · [λ (a/n)^4 − 24Q0/n⁴],
    λ = (1−2/n)(1−4/n)(1−6/n).

Indeed each inactive four-set occurs in at most D deep members. Since (a/n)^4≥1/16, defining η=λ−16(K−2)(K−3)_+/n² lets us replace the bracket by η(a/n)^4. The elementary inequality (1+z)^4/(1+2z)^3≥16/27 for z≥0, with z=y/A, gives D(a/n)^4≥(16/27)A. Hence, whenever η≥0,

    24M/n⁶ ≥ (16/27) η · A/n².                       (1)

The scalar inequality follows by expanding the difference numerator as (z−1)^2(27z²+34z+11).

## Active quadruples and plane capacities

An active triple, when it has a container, has rank-three or higher closure, because it is in no rank-two closed set and all singletons are present. For any rank-three member P, every active triple in P therefore generates P. Distinct rank-three sets pack active triples. Also every active four-set in a rank-three P generates P. A four-set whose closure has rank at least four has at most n−3 containers. This is the height-two size bound after taking complements relative to its avoidance universe, which has at most n−4 coordinates. Such a family has at most m+1 sets on m coordinates, because complements of its proper members are disjoint and nonempty. Rank-three P has at most B(n−|P|) containers, where B(m)=1+m+binom(m,2), by the analogous height-three bound. Since G excludes U, m≥1 and B(m)≤(m+1)^2/2. [Height-three bound, Lemma 4.1](https://we-solve.github.io/contributions/frankl-s-union-closed-sets-conjecture-964c25bb/attempt-3/r1/#manuscript)

Distinct rank-three sets P,Q intersect in a closed set of rank at most two, hence in at most K points. Also at most n−3 G-members contain both. If any such members exist, their intersection strictly contains P and thus has rank at least four.

For a rank-three P of size k>K, every proper closed trace X∩P has size at most K. If g(P) is the number of members above P, summing coordinate marginals inside P gives

    kt ≤ k g(P)+K(2t−g(P)),
    g(P) ≥ t(1−K/(k−K)).                            (2)

If L≥n^{3/2}, then for fixed K and all sufficiently large n at most two rank-three P have size at least √n. Otherwise the union of the three container families would have size at least 3t(1−K/(√n−K))−3(n−3)>2t by (2) and t≥L+1.

## Fourth-moment bound using at most two large planes

Take any threshold T with at most two rank-three closed sets of size at least T. For a rank-three set P of size k<T, the number of its active four-sets is at most (k−3)/3 times its number of active triples. This counts all four-set/triple incidences inside P, using at least three active triples per active four-set. Its container capacity is at most n²/2. After summing disjoint triple budgets and normalizing by n⁶/24, the small-plane contribution is at most 2T/(3n).

For a large P, write x=k/n. Counting all its four-sets against the height-three capacity gives normalized contribution at most x⁴(1−x+1/n)^2/2. If two exist, their normalized sizes x,y obey x+y≤1+K/n. For x+y≤1 one has

    f(x)+f(y) ≤ 1/32,  with f(x)=x⁴(1−x)^2.

To see this, if both are at most 2/3 they can be increased within [0,2/3] to sum 1, where f is nondecreasing in each variable. At sum 1 the expression is w²(1−2w), w=x(1−x)∈[0,1/4], whose maximum is 1/32. If one is at least 2/3, that value contributes at most 16/729 and the other at most 4/729, with sum smaller than 1/32. Since |f'|≤6 on [0,1], the possible excess K/n costs at most 6K/n. The 1/n shifts cost at most another 6/n before dividing by two. These bounds also hold with just one large plane by adding a zero parameter.

The rank-four-or-higher contribution is at most binom(n,4)(n−3), or at most 1/n after normalization. Adding all three parts,

    24M/n⁶ ≤ 1/64 + 2T/(3n) + (3K+4)/n.            (3)

Use T=√n for the asymptotic statement. Comparing (1) with (3) gives L≤(27/1024)n²+O_K(n^{3/2}) since η=1−O_K(1/n).

For the explicit finite case, at least 90% rank-two pairs and K≤6 imply L≥(3/100)n(n−1), since each line contains at most 15 pairs. Take T=n/400≥250. Every large plane would have g(P)≥(119/122)t. Three such planes would have total union at least (357/122)t−3(n−3)>2t, using t≥L+1 and n≥100,000. Thus (3) holds. Using A/n²≥3/100−103/(100n) and η≥1−12/n−192/n², the contradiction follows by the rational comparison at n₀=100,000,

    (16/27)(3/100−103/(100 n₀))(1−12/n₀−192/n₀²)
      > 1/64+1/600+22/n₀.

The lower side's factors increase in n, and the upper side decreases. This version requires neither a minimal counterexample nor previously published small-universe classifications.

## Verification

The replay independently generated 1,050 intersection-closed families. It checked 22,184 rank-two lines, 44,636 active four-set fibers, 33,858 inactive four-sets, 13,713 plane marginal bounds and 125,752 pairwise plane intersection and common-container caps. It verified the exact finite cutoff and 125,751 points of the finite arithmetic grid for the two-plane maximization. Runnable replay at frankl-height-six-two-large-planes-replay.js. The argument above is a written proof awaiting independent review and complete Lean verification.

## Refinements: linear error and improved finite density
The large-plane cutoff need not grow with n. Use T=5K; (2) gives g≥3t/4 for each large plane. If t>12(n−3), three large-plane occurrence families would have union at least 9t/4−3(n−3)>2t, contradiction. If L+1≤12(n−3), then L=O(n) already, since t≥L+1; otherwise the large-plane argument applies. In (3) choose T=5K to obtain L≤(27/1024)n²+O_K(n), improving the error exponent without changing the leading constant. More generally the bound has error O(Kn) for K=o(n): (3) contributes O(K/n), while η=1−O(1/n+K²/n²) and K²≤Kn in the relevant range.
The boundary cost of the large planes can also be tightened. On [0,1], the one-sided Lipschitz difference f(y)−f(x)≤y−x for x≤y follows from r(z)=z²(1−z), f=r², r≤4/27, and r(y)−r(x)≤2(y−x); hence trimming their total size by ≤K/n costs ≤K/n before the factor 1/2. The coordinate shift satisfies x⁴(1−x+h)²≤f(x)+h for 0≤h≤1/2 (use x⁴(1−x)≤1/4 and h²≤h/2). Thus the two large-plane correction is at most K/(2n)+1/n, and the full normalized upper is 1/64 + 2T/(3n) + (K/2+2)/n. For K≤6 take T=25. Any large plane then has g≥13t/19, so three are impossible if t>57(n−3). With at least 81% rank-two pairs and n≥100,000, t≥L+1≥(27/1000)n(n−1)+1, making this safe. The lower/upper exact comparison at n=100,000 is the lemma margin81, and both move monotonically in the required directions. The same bounds yield 80% at n≥200,000 with lemma margin80. In general K≤6 asymptotic rank-two density in a hypothetical no-majority family is at most 405/512+O(1/n), since one line covers at most 15 pairs. These results still require every singleton deletion and short rank-two lines. They do not prove the general case.
Lean (4.34.1) checked the two-variable normalized maximum, one-sided Lipschitz bound, shift inequality and exact margins with the standard three axioms, not the global counting/jensen. The original exact replay was independently rerun: all 1,050 families, 22,184 lines, 44,636 active four-set fibers, 13,713 plane marginals and 125,752 plane-pair caps passed. No priority claim or external write.
