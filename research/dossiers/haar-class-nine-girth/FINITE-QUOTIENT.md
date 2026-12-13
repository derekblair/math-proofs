# A smaller finite quotient attaining the free Haar girth

For class c ≥ 1, write g for the girth of the Haar graph on the rank-two free nilpotent group with normalized ports 1,a,b. Let N count the cyclically nonbacktracking port words of positive even length less than g. There is a connected finite class-at-most-c Haar graph of girth exactly g on at most

    2 p^(c(c+1)/2)

vertices, for every prime p > max{N+3, binom(g+c-1,c)}. In particular N < 2^g, so the logarithm of this size is O(c²(g+c log(g+c))). This is an existence bound, not an efficient algorithm for choosing coordinates or a numerical determination of g.

Use the usual integral Magnus expansion a ↦ 1+X and b ↦ 1+Y. Now substitute X = sum_i x_i E_(i,i+1) and Y = sum_i y_i E_(i,i+1), where the 2c position-specific variables commute and matrices have size c+1. Under this substitution the coefficient of each degree-k word becomes the coefficient of a different monomial in the (1,k+1)-entry: pick x_i or y_i independently according to the i-th letter. Thus if a word is nontrivial modulo gamma_(c+1), the classical Magnus criterion gives a nonzero polynomial entry of degree k ≤ c. Each entry is multi-affine in the position-specific variables.

For each short port word select such an entry. It exists: an identity in the free graph would be a nonbacktracking closed walk and contain a cycle shorter than g. A coefficient in degree k has absolute value at most binom(L+k-1,k), where L is the port length: expanding the at most L factors gives at most that many weak compositions of k into factor degrees, and any one composition contributes at most one signed unit to a specified monomial. Thus the selected polynomial survives reduction modulo p under the stated bound.

Multiply the N nonzero entries and x_1, y_1, x_1−y_1. Their product is nonzero over F_p and has degree at most N+3 in any individual variable. A nonzero polynomial with degree strictly less than p in each variable cannot vanish on all of F_p^(2c): use the univariate root bound, then induct on the variables. Choose a nonvanishing evaluation. The resulting unitriangular matrices have distinct ports 1,a,b and preserve nontriviality of every short word. The subgroup they generate gives a connected finite Haar graph with no shorter cycle; the original shortest free word survives as a nonbacktracking closed walk and hence yields girth at most g. The group has at most p^(c(c+1)/2) elements.

This improves the direct truncated-algebra size estimate in README.md, whose group has as many as p^(2^(c+1)−2) elements at the same p. The position-indexed Magnus substitution is classical in spirit and not claimed novel. The finite specialization bound above is written, not Lean-verified. The arithmetic replay compares exact truncated Magnus evaluations with independent matrix multiplication.
