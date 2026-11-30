# Two-sided endpoint counting in height-three interval orders

Let P be a finite interval order of height exactly three in its canonical interval representation on {1,…,m}: x<y iff its right endpoint r(x) is smaller than the other's left endpoint l(y), and every 1,…,m occurs as both a left and a right endpoint. Here m is the magnitude. If there are twins they are immediately balanced by swapping them, so assume each type occurs once. Let s count middle elements, those neither minimal nor maximal. Write a=max l(w), b=min r(w) over the middle elements. Then a≤b: the middle elements form an antichain and their intervals have a common point.

Two consequences are:
1. **Balance:** if `m+b−a > 2 floor((2s+1)/3)+3`, there is an incomparable pair balanced between 1/3 and 2/3. In particular `m≥2 floor((2s+1)/3)+4` suffices, compared to the `m≥4s+4` sparse-middle criterion in [Eriksson's November 29, 2026 preprint](https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/versions/v1/). The result is conditional on this size bound, not all height-three or all interval orders.
2. **Majority adjacency:** if all pairwise extension probabilities are strictly oriented at 1/2 and the resulting majority tournament is transitive, then `m≥2s+4` ensures an adjacent balanced pair in its majority order. The condition is about adjacency in the majority ranking, not about a generic linear extension.

The preprint is not peer reviewed. We use and recall its separator bijection, then give a separate endpoint count; no claim of priority.

## The separation test

For incomparable x,y with identical strict lower sets, suppose the strict upper set of x is the strict upper set of y plus one element w, and every successor of w is also a successor of y. Then the chance that y precedes x is in [1/3,1/2]. To see this, classify extensions into y before x (therefore y,x,w in that order), x before y before w, and x before w before y. Swapping x and y bijects the first two classes: neither may cross a strict lower neighbor, and the extra upper neighbor w stays beyond both. In the third class, swapping w and y injects into the second. Every element between w and y is neither above w (it would then be above y) nor below y (it would then be below x). Also w and y are incomparable. Thus the swaps respect the poset relations. The symmetric lower-set criterion follows by reversing all orders.

In the height-three representation every minimum is [1,r], every nonminimal maximum is [l,m], and the middle intervals have l≥2 and r≤m−1. Indeed an interval with l>1 has a predecessor because some interval ends at l−1; similarly r<m gives a successor. A chain of two middle elements would extend to a chain of four, so the middle intervals are pairwise intersecting. An isolated interval [1,m] can be treated among the minima; it is not used in the candidate bands below.

A consecutive pair of present minima [1,i−1],[1,i] is balanced whenever exactly one interval starts at i. Their upper sets differ by that interval w, and r(w)≥i means every successor of w lies above [1,i]. Dually a consecutive pair of present maxima [i,m],[i+1,m] is balanced whenever exactly one interval ends at i. Its left endpoint is at most i, so its predecessors lie below [i,m], as required. This singleton test works even if w is itself a middle interval.

## Improved balance threshold

In the right band `i=a+1,…,m−1` of length R=m−a−1, consecutive maxima at i,i+1 always exist: a canonical left endpoint beyond a can only belong to a maximal interval, with one type per left endpoint. If there is no singleton-separator pair, each of these right endpoints i must occur at least twice in total; otherwise that pair of maxima is a witness. Write A_i for the indicator of minimum [1,i] and B_i for the number of middle intervals ending at i. There is no maximum ending at i<m. Thus B_i≥2−A_i. Moreover there cannot be consecutive ones in the band’s A string: such a pair of minima would have a singleton separator, because the successor difference is the sole maximal interval starting at the second index. Therefore Σ_i A_i≤ceil(R/2), and
`s≥Σ_i B_i≥2R−ceil(R/2)=floor(3R/2)`.

Apply the dual argument in the left band `i=2,…,b−1` of length L=b−2. It gives s≥floor(3L/2). Hence R,L≤floor((2s+1)/3), and adding yields the stated obstruction `m+b−a≤2 floor((2s+1)/3)+3` if there is no singleton witness. Its contrapositive proves the balance threshold. Computing the endpoint counts and scanning the two bands identifies a guaranteed pair without computing any linear-extension counts.

## Improved adjacent-majority threshold

Choose any integer t∈[a,b] and now use disjoint bands i=t+1,…,m−1 on the right and i=2,…,t−1 on the left, with lengths R,L, so R+L=m−3. In the right band let A denote the count of present minima and B the number of middle right endpoints there, with multiplicity. If M is the number of singleton right endpoints, then positivity of every canonical endpoint gives `M≥2R−A−B`. These M positions give M distinct balanced maximum bonds. In addition let J count adjacent present-minimum pairs within the right band. Decomposing the binary presence string into runs gives `J≥2A−R−1`: each run of ones loses one possible adjacency and there are at most (R−A)+1 such runs. Each of these J bonds is balanced using the sole maximal separator. Thus the right candidate count C_R=M+J satisfies
`2C_R≥2M+J≥3R−2B−1`.
Dually the left band has `2C_L≥3L−2B'−1` with B' at most s. The two lists are disjoint, giving total `2C≥3m−4s−11`.

In the strict transitive majority ranking, all minima precede the nonminimal maxima: for an incomparable minimal x and maximal y their lower and upper inclusions permit the swap injection from y before x into x before y, so strictness fixes the direction. Within the minimum labels the ranking follows increasing right endpoints, and within nonminimal maximum labels increasing left endpoints, by the same inclusion swap. An isolated minimum [1,m], if present, lies after all other minima and before all nonminimal maxima. Thus the only labels that can lie between the ends of any of the C candidate bonds are middle elements. The open ranking intervals of the candidate bonds are pairwise disjoint: in their own layer the bonds join consecutive entries, and the minimum and maximum layers are separated. Each middle element spoils adjacency for at most one candidate. If m≥2s+4, the arithmetic gives 2C>2s, so some balanced candidate is genuinely adjacent in the majority ranking.

The local Lean file checks binary-run, singleton and threshold arithmetic. The mathematical reduction to linear extensions and canonical interval orders is written, not an end-to-end Lean proof. The exact finite replay independently checks interval fixtures and the counting rules. The unrestricted 1/3–2/3 conjecture remains open.

## The singleton-separator method is sharp

There is an unbounded family at equality in the obstruction, with no singleton separator of either orientation anywhere in the order. This does not show that the balance guarantee itself is sharp: a different argument can still find a balanced pair.

Fix u≥4, put R=2u+1, t=R+2, and m=2R+3. Include minima [1,i] for 1≤i<t and for i=t+j with odd j in 1,…,R. Include maxima [i,m] for t<i≤m and for i=1+j with odd j in 1,…,R. For middle intervals include [t,t] and [1+i,t+j] for each edge (i,j) of the following bipartite graph on two copies of 1,…,R:

* Start with all matching edges (i,i).
* Add the even-cycle edges (i,i+2) for even i<R, wrapping R−1 back to 2.
* In the original matching, transpose partners 1 and 2, and partners R and 4.

Each odd vertex has degree one and each even vertex degree two on either side. Thus the total numbers starting at each left-band index and ending at each right-band index are exactly two; all opposite-band endpoints are present as minima or maxima. The central interval ensures both endpoints t occur, and every endpoint occurs. All middle intervals meet t and lie above some minimum and below some maximum. This is twin-free of height exactly three, with a=b=t, s=(3R−1)/2+1=3u+2 and m=2 floor((2s+1)/3)+3.

To rule out upper separators, identical lower sets force identical left endpoints by canonicity. A singleton difference of upper sets forces consecutive right endpoints, the larger of which must have exactly one interval starting there. Among minima, successive right endpoints are either in the full left band, where there are two starts, or separated by at least two. Among middle intervals at a shared left endpoint, right endpoints are nonconsecutive. Indeed every unchanged even row has two even neighbors, row 2 has neighbors 1 and 4, and row 4 has neighbors R and 6 (separated since R≥9). Odd rows have only one neighbor. Finally a middle interval and maximum sharing a left endpoint can be consecutive only at r=m−1, whose column R is matched to the even row 4 where no maximum starts. The central interval shares neither endpoint with another interval. The dual argument uses the same degree and multiplicity facts: unchanged even columns have even neighbors; column 2 has neighbors 1 and R−1, column 4 has neighbors 2 and R; the sole neighbor of row 1 is the even column 2 where there is no minimum ending. Hence neither separator scan can be improved by one uniformly, even if all comparable endpoint-inclusion pairs are searched. The replay checks the entire endpoint criterion for 200 sizes.
