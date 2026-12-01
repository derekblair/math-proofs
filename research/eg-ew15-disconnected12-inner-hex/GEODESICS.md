# Opposite-port geodesic tradeoff in the four-port case

In either motif in PROOF.md, let H consist of the connected strict interior and the four inward port edges, with p,q,r,b as leaves. Use distances in H. Take a shortest p–r path P and a shortest b–q path Q. Alternation on the face boundary requires intersection, and interior cubicity gives a shared edge. Replace Q's portion between its first and last meetings with P by the equal-length subpath of P; both portions are geodesics between their endpoints. The tails are disjoint from P, so the result is still a simple shortest b–q path. Its first and last meetings are distinct: at an isolated meeting two distinct paths with four different endpoints would use four incident edges. The resulting union has one shared segment of length e≥1 and four positive legs. After a possible p/r interchange, denote the p and b legs at one end by a,s, and the r and q legs at the other by d,t. Put L=a+d+e and K=s+t+e.

The two b-to-off-rim paths have lengths s+a and s+L−a. Both avoid {2,4,6,12,14,28,30}, since the short outside boundary connectors have lengths 2 and 4 and cannot close a dyadic cycle. The two q-to-off-rim paths similarly have lengths t+d and t+L−d, both avoiding {3,5,7,11,15,21,27,31} by the outside connectors of lengths 1,5,11. The short exact control exhausts positive a,d,e for each L=3,5,7, and uses the least positive s and t allowed by these necessary tests. The resulting lower bounds are:

| d_H(p,r) | lower bound on d_H(b,q) |
|---|---:|
| 3 | 14 |
| 5 | 11 |
| 7 | 7 |

The geodesic of length K has K−1 strict interior vertices. Each has a third edge off the geodesic: a chord would contradict shortestness. At most two go to other ports p,r. Any off-path interior vertex touches at most two vertices of this geodesic: distance ≥3 between the neighbors could be shortened via that vertex, and distance 2 creates a 4-cycle. Thus the number n of strict interior vertices satisfies n≥K−1+ceil((K−3)/2). If L=3, K≥14 implies n≥19, hence n≥20 because four ports require n even.

This only constrains these two possible motifs. It does not imply that either motif occurs or exclude arbitrary-size interiors.
