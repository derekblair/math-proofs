# Four-center surjective profiles: the shared-center dichotomy

In a surjective coordinate of an ordered four-center instance over three symbols, exactly one pair of centers shares a symbol. Let $E$ be the nonempty set of duplicated pair types used. Consider a sequence of instances of dimensions $n=3k+1$ and ordered match caps $(k,k+1,k+2,k+3)$. Assume that $E$ is fixed and every type in $E$ occurs in at least $\varepsilon n$ coordinates for a fixed $\varepsilon>0$; no types outside $E$ occur. For a uniform random word, the fraction passing all four match caps is:

* $\Theta_{\varepsilon}(1/n)$ if the pairs in $E$ share a common center;
* $\Theta_{\varepsilon}(1)$ if they do not.

In particular this subsumes the asymptotic disparity between the pure and balanced profiles in [the explicit examples](BALANCING.md). It concerns only the four one-sided match caps, not the burning conjecture or Tokushige's all-shifts constraint. Vanishing-proportion types are not included in this dichotomy.

## Block direction spaces

For a pair $e=\{i,j\}$ and complementary singleton centers $r,s$, the three possible match increment vectors are
$e_i+e_j,e_r,e_s$ in standard basis notation. Let $V_e$ span their differences. A vector $z$ is orthogonal to $V_e$ exactly if $z_i+z_j=z_r=z_s$. This turns combined rank into a calculation on the pair graph.

If there are two disjoint pairs, their equations force $z=0$: each pair's two coordinates are equal from the other equation, and the resulting two values would each be twice the other. If the pairs include a triangle, the first two incident pairs force the three non-hub coordinates equal and the hub coordinate zero; the third edge of the triangle then forces the common value zero. Any family of edges with no common vertex either contains disjoint pairs or contains a triangle (take two intersecting edges and an edge excluding their shared vertex). Consequently the sum of the block direction spaces is all of $\mathbb{R}^4$ in the no-common-center case.

There are therefore block deviation directions whose sum is $(-1,-1,-1,-1)$. Implement them at scale $\sqrt n$ by prescribing, in each block, two independent symbol counts in integer windows of width $\delta\sqrt n$ about their specified means plus the deviations. The third symbol count is the block size minus those two. For a sufficiently small fixed $\delta$ all four total match counts decrease from their respective $n/3$ means by at least $\sqrt n/2$. Positivity of the block proportions makes every prescribed count positive for large $n$. Stirling gives probability $\Theta_\varepsilon(1/n)$ to each such individual block histogram and $\Theta(n)$ histograms in each two-dimensional window. Independence yields a fixed positive lower bound for the event over all blocks. The probability is bounded above by one.

## Common-center case

Remove the common center $h$. The three remaining centers have distinct symbols in every coordinate, so their aggregate match vector is an ordinary equal-probability three-way multinomial. Its caps sum to $n+O(1)$; there are only $O(1)$ allowed count triples, each of mass $O(1/n)$. This proves the upper bound even without imposing the cap on $h$.

If only one pair type occurs, the removed center has the same match count as one of the remaining three. The resulting three effective caps allow a balanced histogram $(k,k,k+1)$ up to permutation: put the $k+1$ on a nonduplicated center of cap at least $k+1$. Its probability is $\Theta(1/n)$.

Otherwise pick two blocks duplicating $h$ with distinct remaining centers $i,j$. In coordinates indexed by the three non-hub centers, prescribe block deviations $e_j-e_i$ and $e_i-e_j$ in those two blocks and zero elsewhere. Their sum is zero, but the hub deviation is $-2$: in each block the hub copies exactly the matched leaf. Choose a fixed balanced total histogram for the three non-hub centers that obeys their caps. In all blocks except one, allow two free count coordinates to range in windows of width $\delta\sqrt n$ around their means plus the prescribed deviations multiplied by $\sqrt n$. Solve the last block's counts by subtracting their sums from the fixed total histogram. Its errors are at most a fixed multiple of $\delta\sqrt n+1$. For sufficiently small $\delta$ the hub therefore has fewer than $n/3-\sqrt n$ matches, meeting its cap. Every constructed count remains nonnegative.

For $s$ used types this event has $\Theta(n^{s-1})$ distinct block histogram combinations, each of probability $\Theta_\varepsilon(n^{-s})$ by the same uniform local Stirling estimate. This proves the lower bound.

## A boundary bound for rare non-star types

Suppose all but $b$ coordinates use pairs incident to one center $h$, not necessarily in fixed proportions, and $b\le n/2$. Condition on the word in those $b$ coordinates. Let $J$ be the total non-hub matches there. The three non-hub counts in the other coordinates are equal-probability multinomial with $n-b$ trials, independently of the conditioned word. Their remaining cap sum minus $n-b$ is $b-J+O(1)$. Thus there are at most $O((1+(b-J)_+)^2)$ allowable count triples. Every triple has probability $O(1/n)$. Since each of the $b$ independent coordinates contributes a bounded count with mean one to $J$, $\mathbb E(J-b)^2=O(b)$. Averaging gives the unconditional upper bound $O((b+1)/n)$. This does not assert a matching lower bound when the non-star proportion vanishes.

Run rank-control.py for an exact rational audit of the ranks for all
63 sets of pair types. The asymptotic proof does not rely on the audit.
