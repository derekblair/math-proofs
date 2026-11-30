# An explicit poset with globally transitive majority but nontransitive two-thirds preference

For a uniformly random linear extension, this 223-element width-three poset has three incomparable vertices x,z,y with

    Pr(x<z) = Pr(z<y) = 0.666862422041872...,
    Pr(x<y)          = 0.666316760669834....

All three probabilities are measured with the indicated order. The full strict majority tournament is transitive; the failure is for the greater-than-two-thirds threshold, not ordinary majority. The target vertices occupy positions 107, 112, 117 in that majority order, so this is **not** a counterexample to the conjecture about consecutive pairs in the majority order, nor to the 1/3–2/3 conjecture. Indeed the same poset has 36 balanced adjacent pairs.

Existence of a failure at the two-thirds threshold was already implied by [Fishburn's 1986 proportional-transitivity upper bound](https://doi.org/10.1016/0095-8956(86)90027-4). Taking both short lower bounds to be 0.68 in that bound gives an outer upper bound about 0.6642. The contribution here is an explicit modest-sized finite instance and exact reproducible verification, including its entire majority order, not a claim of priority for threshold failure.

## The poset

Take a backbone chain A_1<...<A_205 and two nine-element chains X_1<...<X_9, Y_1<...<Y_9. Add comparison A_90<X_1 and comparison Y_9<A_116, and take transitive closure. Let x=X_1, z=A_103, y=Y_9. There are no comparisons among x,z,y. By reversing the backbone and swapping the two side chains while reversing each, an order-reversing bijection exchanges x and y and fixes z; this makes the two short probabilities equal.

Each linear extension is uniquely a word in the three chain names with their fixed multiplicities, subject only to the two added boundary constraints. Cut the word at A_90 and A_116. Before the first cut, there are 89 backbone letters and i Y letters; after the second, there are 89 backbone letters and 9-j X letters. Between the cuts there are m=25 backbone letters, j X letters, and 9-i Y letters. For each i,j in [0,9], the exterior multiplier is

    W(i,j) = choose(89+i,i) choose(89+9-j,9-j).

The unconstrained middle count is choose(m+j,j) choose(m+j+9-i,9-i). For the complement of x<z, no X can occur before the 13th middle backbone letter. The corresponding count is choose(12+j,j) choose(m+j+9-i,9-i): first arrange the backbone and X, then interleave the fixed number of Y letters arbitrarily. For the complement of x<y, all the middle Y letters precede all middle X letters; after choosing that fixed mixed-chain subsequence, interleave the m backbone letters in choose(m+j+9-i,m) ways. This formula also covers i=9 or j=0, where the complement is automatic.

Summing these counts gives

    total                       234905028726770229262050460
    x before z (or z before y)  156649336406549555102090375
    x before y                  156521157806275909266847929

The [Lean file](TwoThirdTransitivity.lean) evaluates the integer sums and checks the strict thresholds in the kernel. The word bijections are written above, not end-to-end formalized. A first replay cross-checks each sum with an exact direct interleaving DP. A second independently uses forward/backward path counts to obtain every pair count, tests zero ties and transitivity by the distinct indegrees of the majority tournament, and checks the target positions and adjacency statistics. No priority or general conjecture claim is made.
