# Two strict replacements for bipartite exteriors at the exceptional hexagon

Work in the [four-distinct-joint exception](../erdos-gyarfas-four-distinct-joints/PROOF.md) of a least-order Erdős–Gyárfás counterexample. In its notation, $F$ is the exterior, and $p,q,r,s$ are the respective exterior joints of $x_1,x_2,y_1,y_2$. Assume $F$ is bipartite. In any proper two-coloring, neither a singleton color class among the four joints nor the split $p,q$ versus $r,s$ can occur.

The original scaffold (including its cut vertex) has seven non-exterior vertices, and the original graph has order $2m+1$ with $|F|=m-6$. All exterior vertices have degree at least three except the joints, which have degree at least two. Recall the known dangerous-offset masks $S_{pq}=S_{rs}={4,6,7}$, $S_{pr}=S_{qs}={3,6,7}$, and $S_{ps}=S_{qr}={3,5,6,8}$. An exterior path of length $Q$ for endpoints $i,j$ satisfies $Q+t$ not a power of two for every $t$ in $S_{ij}$; see the linked proof and exact replay. These masks do not require that the exterior path avoid other joints.

**Case 1: $p,q$ are one color, $r,s$ the other.** Replace the entire scaffold by a three-vertex path $u,w,v$, attaching $p$ to $w$, $q,r$ to $u$, and $s$ to $v$. This restores the exterior degrees, leaves $v$ alone of degree two, and gives $u,w$ degree three. The new scaffold is a tree. Single scaffold excursions have these exact lengths:

| Endpoint pair | $pq$ | $pr$ | $ps$ | $qr$ | $qs$ | $rs$ |
|---|---|---|---|---|---|---|
| Length | 3 | 3 | 3 | 2 | 4 | 4 |

Any exterior segment has even length at equal colors, odd at opposite colors. Thus only $pr,ps,rs$ can create an even cycle through one scaffold excursion; their shifts $3,3,4$ are in the old masks. Two excursions in a simple cycle must be vertex-disjoint, and the only disjoint scaffold pair is $ps$ with $qr$, of total length 5. The total exterior length has even parity because each of the four joint vertices occurs as an endpoint exactly once and two have each color. The resulting cycle is odd.

**Case 2: one joint differs in color from the other three.** Swapping socket indices or exchanging the two sides of the hexagon acts transitively on joints, so assume $p$ is the singleton. Use the same path as in Case 1, but contract the scaffold edge $qu$, obtaining fresh vertices $w,v$ and edges $qw,wv,pw,rq,sv$. The new edge $rq$ is not in $F$: no two distinct joints are adjacent in $F$. The degree of $q$ grows by two from its exterior value; all other joint degrees are restored, $w$ has degree three, and $v$ alone has degree two. The scaffold is again a tree.

| Endpoint pair | $pq$ | $pr$ | $ps$ | $qr$ | $qs$ | $rs$ |
|---|---|---|---|---|---|---|
| Length | 2 | 3 | 3 | 1 | 3 | 4 |

Once again the only parity-compatible one-excursion pairs are $pr,ps,rs$ with the same verified shifts. The only disjoint pair of scaffold excursions is $ps$ with $qr$, now of total length 4. The total exterior length is odd because the joint color split is one versus three, so the cycle is odd.

In either replacement, a simple mixed cycle switches between exterior and scaffold at a positive even number of distinct joint vertices. The two- and four-switch situations are precisely the one- and two-excursion cases just verified. This also covers a path passing through a non-switching joint inside one part, including $q$ in Case 2. Exterior-only cycles are old, and there are no scaffold-only cycles. Thus all forbidden lengths are absent.

Finally double the new graph at its lone degree-two vertex $v$. The result has minimum degree at least three and still no forbidden cycle, because a simple cycle cannot pass between copies glued at a single vertex. Its order is at most $2(|F|+3)-1=2m-7<2m+1$, contradicting minimality.

This eliminates five of the eight four-joint binary color patterns up to a global color swap. The all-same pattern and balanced matched or unmatched patterns remain, along with nonbipartite exteriors. This is not a proof of Erdős–Gyárfás and is not Lean-verified.
