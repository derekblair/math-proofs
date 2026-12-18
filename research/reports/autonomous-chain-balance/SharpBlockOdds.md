# Sharp block form of the Fishburn-Shepp odds inequality

Let P be any finite poset, a a distinguished point, N=|P|-1, and X,Y disjoint nonempty groups of sizes u,v outside a. In a uniform linear extension, let C_ij count the extensions in which the whole of X is on side i of a and the whole of Y is on side j of a, with 1 meaning before. Extensions splitting a group do not belong to these four cells. Set c=floor((N-u-v)/2) and d=ceil((N-u-v)/2). Then

$$
C_{00}C_{11}\ \ge\
\frac{(c+u+v)!\,c!\,(d+u+v)!\,d!}
     {(c+u)!\,(c+v)!\,(d+u)!\,(d+v)!}
C_{01}C_{10}.
$$

The constant is attained for every N,u,v with u+v≤N. For u=v=1 this is exactly the known sharp [Fishburn odds ratio](https://posets.tcs.uj.edu.pl/archive/attachements/Papers/117-DM-Correlation.pdf), not a new claim about the singleton case. The block result is presented as a consequence of the known normalized Fishburn inequality and the four-functions theorem. No absolute priority claim is made.

## Proof

Let Q=P minus a. If I is the set before a, its fiber count is
\(w(I)=e(Q[I])e(Q[Q\setminus I])\) for ideals I containing all predecessors of a and none of its successors; put w=0 otherwise. This is the concatenation bijection. Feasible ideals form an interval sublattice (of the ideal lattice).

Write \(c'=|I\cap J|, d'=|Q\setminus(I\cup J)|, u'=|I\setminus J|,v'=|J\setminus I|\). Apply Fishburn's normalized ideal inequality to I,J and to their complements in the dual poset:
\[
\frac{e(I\cap J)}{|I\cap J|!}\frac{e(I\cup J)}{|I\cup J|!}\ \ge\
\frac{e(I)}{|I|!}\frac{e(J)}{|J|!}.
\]
The reference for the ideal inequality is [Chan–Pak, Eq. (8.2), quoting Fishburn](https://www.math.ucla.edu/~pak/papers/Correlation13.pdf). Multiplying the primal and dual inequalities gives
\(w(I\cap J)w(I\cup J)\ge F(c',d';u',v')\,w(I)w(J)\), with F the displayed factorial factor but using the primed sizes.

For the two off-diagonal cells, we have \(u'\ge u,v'\ge v\), up to exchanging I,J. The factor is the product over i=1,...,u' of
\[
(1+v'/(c'+i))(1+v'/(d'+i)).
\]
It is increasing in u',v' and decreasing in c',d'. Move the extra u'-u and v'-v elements into the common and exterior sizes to lower the factor and preserve the total N. With u,v fixed, among c'+d'=N-u-v the new factor is minimized at balanced sizes: if s=c'+i and t=d'+i, the paired factor is \(1+v(s+t+v)/(st)\); moving one unit from the larger to the smaller increases st if their gap is at least two. Hence the bound by \(F(c,d;u,v)\) holds for every cross-cell I,J.

Take \(\alpha=w1_{10}\), \(\beta=w1_{01}\), \(\gamma=w1_{00}\), \(\delta=w1_{11}\) as functions on subsets of Q. Scale \(\alpha\) by \(F(c,d;u,v)\). The pointwise four-functions inequality holds by the preceding argument, since for cross-cell I,J their meet puts both groups after a and their join puts both before. If either off-diagonal weight is zero it holds trivially. Sum by [Ahlswede–Daykin](https://math.bme.hu/~balint/oktatas/perkolacio/percolation_papers/ahlswede_daykin.pdf). No assumption about comparisons between X and Y is needed.

**Sharpness.** An ordinal chain of blocks C<a<D with |C|=c, |D|=d is a component disjoint from X and Y; X and Y are themselves disjoint from one another in the poset. Internal orders of the four blocks can be arbitrary. Each cell forces the entire predecessor set to C plus the groups selected by its bits. The shuffle formula makes the normalized counts factor over the separate components; their internal factors cancel from the odds ratio, leaving F exactly. In the singleton case this is the standard centered-anchor construction.

## Rank vectors and application limits

The same four-functions proof applies to any collection of disjoint chains and their exact ranks relative to a. The selected predecessor subsets of each chain are prefixes, so for fixed rank vectors r,s, their meet and join have coordinatewise min/max. Count how many marked elements occur in r's prefixes but not s's (u), and conversely (v); if both are positive, the factor above applies to the mixed-rank product. The unquantified log-supermodularity also holds when u or v is zero. The remaining size constraints on shared marked prefixes/suffixes may strengthen the constant further. This extends to specified whole-block sides; when several other block sides are fixed, the meet and join preserve them.

These quantitative rank inequalities could tighten the nested-slot relaxation, after accounting for the ambient N. In contrast, conditional determinant inequalities for bounded rank rectangles are independent of ambient N and are already used in the finite 101/400 certificate. Neither argument settles 1/3–2/3, arbitrary width three, or the unrelated cross-product conjecture for gaps between fixed elements.

## Verification

Run `node sharp-block-odds-replay.cjs`. Independent subset DP and literal extension witnesses: 256 fixtures, 79,501 predecessor ideal pairs, 45,683 positive-sided balancing comparisons of factorial ratios, 5,416 block tables including 723 with positive off-diagonal product, 2,416 literal extensions, 286 sharp fixtures across all eligible N,u,v for N≤12, and 1,001 finite balance checks. `lean SharpBlockOddsArithmetic.lean` checks four local arithmetic facts about ratios and moving toward balance, plus the exact minimal-pivot counterexample, not the external theorems, the full poset theorem, or the 1/3–2/3 conjecture.

Indexed primary sources confirm the singleton constant and the normalized Fishburn inequality. Direct Google retrieval did not succeed; do not read this as a priority assertion.

## A dimension-free bound for a minimal pivot and independent groups

There is a different sharp factor when a is minimal and X and Y are disjoint components (each may have arbitrary internal order and has no relations to the other components). Draw independent continuous uniform labels, conditioned on the poset order. Their induced extension is uniform. Given labels in a's component other than a, its own label T is uniform on [0,M], where M is the lowest label of any successor of a (or 1 if there are none). Equivalently, T=U M with U uniform and independent of M under the conditional law of that component.

The group's all-on-one-side probabilities given T=t are \(t^u,(1-t)^u\) for X and \(t^v,(1-t)^v\) for Y: scaling an order polytope in the group's independent coordinates gives these powers. Hence its block odds ratio is
\[
\frac{\mathbb E[T^{u+v}]\,\mathbb E[(1-T)^{u+v}]}
{\mathbb E[T^u(1-T)^v]\,\mathbb E[T^v(1-T)^u]}
\ \ge\ \frac{\mathbb E[T^{u+v}]}{\mathbb E[T^u]\mathbb E[T^v]}
\ \ge\ \frac{(u+1)(v+1)}{u+v+1}.
\]
The first step uses opposite monotonicity in each denominator and same monotonicity of the two powers of 1-T. The second uses the uniform-factor moments and positive association of two powers of M, all just the one-variable covariance inequality.

This constant is asymptotically attained. In a's component put a below the k-th point of an m-chain, with no further relations except closure. Conditioning a's uniform label to lie below that order statistic size-biases its Beta(k,m+1-k) law to Beta(k+1,m+1-k). For fixed moment s, \(\mathbb E M^s=(k+1)^{\overline{s}}/(m+2)^{\overline{s}}\). Then k→∞ and k/m→0 make \(M/(k/m)\) converge in each fixed moment to 1, and in cross moments \(T^s(1-T)^j\) has the same leading term as \(T^s\), by expanding the fixed power j. This attains the dimension-free constant as a limit.

For singleton independent probes it is 4/3, not 2. With m=10,k=3 the four exact counts are (332,58,58,20), so the odds ratio is 1660/841<2 even with a minimal. A discrete way to check these counts is to sum over a's allowed gaps j=0,1,2 in the chain. In gap j the contributions are \((m-j+1)(m-j+2)\), twice the type \((j+1)(m-j+1)\) separately for the off-diagonals, and \((j+1)(j+2)\), respectively. This refutes the tempting factor-2 extension; the 4/3 guarantee just proved is restricted to independent singleton probes, and we do not assert it for arbitrary probes.
