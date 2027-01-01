# Cross-bump moment oracle: exact algorithm and replay

Given a quotient poset $Q$ on $w$ types and positive populations $r=(r_i)$, a valid word uses $r_i$ copies of type $i$, with every copy of $i$ before every copy of $j$ when $i<_Q j$. This oracle returns the exact histogram of comparable adjacent pairs of distinct types, optionally restricted to words starting with type $f$.

A comparable adjacent step must be from its type's last occurrence $L_i$ to the next type's first $F_j$. If $i<_Q j$ were not a cover, all copies of an intervening type would have to occur strictly between these two letters; at least one exists by positivity. Every cover therefore contributes a binary event. Mark $F_i,L_i$, using the same marker when $r_i=1$, and impose $F_i<L_i$ when they differ. Across types impose $L_i<F_j$ for all $i<_Qj$.

~~~
E := the set of quotient covers
M := zeros(|E|+1)
for S ⊆ E:
    add the forced adjacency links L_i → F_j for (i,j) ∈ S
    reject S if the forced links branch or cycle
    blocks := the forced paths, including singleton markers
    reject S if a marker-order condition fails inside its block
    G := project all cross-block marker-order conditions onto blocks
    if first type f is prescribed:
        require F_f to start its block
        restrict the topological orders of G to place that block first
    for each topological order of G (or none when cyclic):
        expand the blocks into an ordered marker skeleton
        discard every gap inside a forced block, and exterior gaps
        for gap g and type i:
            D[g,i] := 1 iff F_i is before g and L_i is after g
        u[i] := max(r[i]-2, 0)
        M[|S|] += exact_gap_coefficient(D, u)
for j from |E| down to 0:
    H[j] := M[j] - ∑_{c>j} choose(c,j)*H[c]
return H
~~~

A valid word containing the required events uniquely determines both its ordered marker skeleton and its ordered middle gap words. Conversely the gap permissions put every middle letter within its marker extremes, and the marker conditions then guarantee all quotient precedence. Omitting the forced-block internal gaps gives adjacency in the whole word, not merely in its markers. The first marker is necessarily the first word symbol, so prescribing it gives exact first conditioning. A one-copy type has one marker, which can be internal to a forced path; this is why identifying its first and last rather than ordering two fake markers matters.

For the exact gap coefficient, an individual gap contributes $(1-\sum_i D_{gi}z_i)^{-1}$, the series of its ordered words. Multiply over gaps and take $[z^u]$. Every query has at most $2w-1$ rows and $w$ columns. There are at most $2^{\binom w2}(2w)!$ queries, so the companion coefficient theorem gives $F(w)n^{O(1)}$ bit time. Counts are at most $w^n$; the number of subsets per moment is bounded in $w$. The final binomial inversion is exact because a word with $c$ events occurs once in the forced count for each of its $\binom{c}{j}$ subsets of size $j$.

To reproduce, run the [standalone oracle replay](prime-cross-moment-oracle.py) alongside the companion [exact coefficient code](le-vertex-cover-fpt.py). It uses the exact generic-minor/CoMoM interpolation implementation for nontrivial connected coefficient factors, as well as elementary closed forms for one-type and one-gap factors. Tiny literal word generation is used only as an independent reference, not inside the numerator oracle. The replay checked 929 histograms on 182 weighted quotient posets, including first conditioning, 8,032 forced-subset checks, and six additional scale checks.
