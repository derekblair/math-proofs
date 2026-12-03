# Uniform local proof for the residue-31 switch

For every (a=31+40z), (zge0), the construction in [RESIDUE31.md](RESIDUE31.md) is well-defined and produces a spanning subgraph of the required degrees and spoke count. It has exactly one path component with the prescribed ends, and might have disjoint cycles. This proof does **not** rule out such cycles; that is the only remaining gap to the uniform rule.

Put (m=a^2+400, k=(11m-a)/20). Then (k^2=-1mod m), since (gcd(m,20)=1). Both (m,k) are odd, with (k)'s parity unchanged under (amapsto a+40) as its increment is (44a+878). Number rim positions (t) starting at index (-1), in the positive direction of the corresponding rim. For each prescribed rim degree (d_t), an incoming edge bit (e) forces outgoing bit (d_t-e). Degree 1 flips the bit. At a defect (degree 0 or 2), the incoming and outgoing bits must both equal its degree divided by two. Thus consecutive defects have compatible bits exactly when their gap is odd for equal defect types and even for different types. Include the wraparound gap.

## Outer rim

For each off-row defect (P(i,j)) its position is
[
 t=i+1+R_j,quad R_j=( (11jmod20)m-ja)/20 .
]
The off-row defects are sorted as follows. The last column is the position at (a=31); every listed position has this same parity for all (z).
    
| ((i,j)) | degree | (t) at 31 |
|---|---:|---:|
| ((-2,13)) |2|183|
| ((1,13)) |2|186|
| ((1,6)) |2|401|
| ((0,17)) |0|451|
| ((-2,8)) |2|531|
| ((1,12)) |2|800|
| ((-1,3)) |0|880|
| ((-2,14)) |2|930|
| ((-2,7)) |2|1145|
| ((1,7)) |2|1148|

The row defects are at 0 and at the consecutive positions (m-a+1,ldots,m-1), all degree 2. The order follows from the increasing residue (11jmod20), breaking ties by (i). It also holds when inserting the negative (j=-4,-1) switch queries: different residues dominate the (le21a/20) linear shift and the (le3) difference in (i). The bound ((m-37a)/20-3>0) at all (age31) keeps these off-row positions away from the wraparound block. The table and parity of the wraparound block give the gap criterion, with the incoming bit at (t=0) equal to 1.

## Inner rim

The row defect (i=-1-s) lies at (skmod m), (0le sle a-1). Set (s=20q+r), (0le rle19), (Q_r=lfloor(a-1-r)/20floor). Then (t=R_r-qa) for (r
e0), with (q=Q_r,ldots,0) in increasing position order. For (r=0), (q=0) gives (t=0), and its other positions (m-qa) come in the last group for (q=Q_0,ldots,1). The groups order by (11rmod20) with that last group assigned residue 20. Indeed the gap from the greatest position of a group (r) to the least of the next group (s) is
[
  [400+a(1+((a-1-s)mod20)+r)]/20>0.
]
This also applies at the initial (t=0) with (r=0) and before the final group with (s=0). Inside each group the gap is (a), odd. For the gaps between groups the displayed coefficient of (a) is 1: when stepping one residue forward, (s=(r+11)mod20); since (a-1=30mod20), the inner remainder is (19-r). Hence each such gap is (a+20). The final position is (m-a) and the wraparound gap is (a).

The four extra defects of form (P(-2,j)) have inner positions (R_1+j) at (j=7,8,13,14). They split a gap (a+20) into (7,1,5,1,a+6), all odd. The four extra defects (P(1,j)) have positions (R_{18}+a+j) at (j=6,7,12,13); the gap splits into (a+6,1,5,1,7), again all odd. These are all degree 2. Thus the inner rim also has the specified bit solution from seed 1.

## The switch

The four spokes of the 12-cycle are present before the switch: their coordinates have (i=-1,0) and (j=-1,-4), distinct from the omitted row and off-row positions by the outer order just proved. No switched vertex is an endpoint. Distinct coordinates of the switch within either rim give distinct positions: their (j)-residues differ, or they have the same (j) and distinct (i).

On the outer rim the queried positive edges start at (P(-1,-1)) and (P(-1,-4)). In the sorted order their preceding defects are respectively (P(-2,8)) and (P(-2,14)), both degree 2. Their distances from these defects are odd, since the values at (a=31) are 83 and 165 and all positions preserve parity. The two edges are therefore absent. On the inner rim the three queried positive edges with (i=0) start at (t=m-k+j), (j=-4,-3,-2), and the greatest preceding defect is (R_{19}), since (m-k=R_{19}+a) and its following gap is (a+20). The three with (i=-1) start at (t=m+j), with preceding defect (m-a). Both sets have distances (a-4,a-3,a-2); thus precisely the middle edge in each set is present. This proves alternation in the cycle order, so the switch conserves every degree while removing four spokes. Initially (m-a-8) spokes were present; now (m-a-12) remain. In particular (3(m-a-12)ge 2m-1) for all (age31).
