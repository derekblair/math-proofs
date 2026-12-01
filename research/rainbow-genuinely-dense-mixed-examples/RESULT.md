# Infinite genuinely dense mixed instances for the sparse-shift theorem

For every t>=3, let F be GF(2^t), n=|F|-1, and properly one-factorize K_(n+1) on F by edge difference x+y. In characteristic two each nonzero c sends x to x+c in a fixed-point-free involution, hence its colors are perfect matchings. Delete 0. Each surviving class has (n-1)/2 edges.

Choose a generator rho of F^*. For j=1,2,4, use the directed cyclic order obtained by repeated multiplication by rho^j, and forget directions when selecting edges. Each ratio is primitive since n is odd, so this runs through F^* once. The edge x--rho^j x has color (1+rho^j)x, which runs through every nonzero color once. Thus each of the three cycles is a rainbow spanning Hamiltonian cycle.

At a fixed color, its edges from two of these cycles cannot agree: from the unordered pair one recovers its ratio up to inverse. The three ratios are pairwise distinct up to inversion because n>=7 and the exponent pairs j,k are distinct and satisfy 0<j+k<n. Restrict any (n+1)/2 colors to their three witnessed alternatives and leave the rest full. Then every distinct retained alternative in every restricted color occurs in an actual global factor; none of those colors is forced.

The allowed edge count is 3(n+1)/2+((n-1)/2)^2 = Theta(n^2). The geometric mean of color sizes is Theta(sqrt(n)), while half the colors have size exactly three. Thus the independent unequal-shift theorem applies with the explicit 2.952^n bound although its fixed-geometric-mean certificate, elementary color-product meet-in-the-middle, and O(E)-wire sparse reduction do not certify such a bound on this family (this is not a lower bound on other algorithms or an assertion that the family is hard). The three constructed factors witness feasibility only; there may be many more.

The replay builds actual fields at n=7,15,31, checks all proper surviving matching colors, and validates the three spanning factors, cross-cycle edge differences and exact final edge counts. This is an illustrative input family, not a new general counting algorithm or priority claim.
