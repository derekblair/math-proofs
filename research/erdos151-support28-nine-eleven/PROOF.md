# Support 28, surplus four: no degree-nine / degree-eleven pair

Use the usual order-62 ambient K4-free, maximum-degree-12,
no-free-13 branch, with an edge-minimal triangle-Ramsey core F
of support 28. This packet excludes the single degree profile in
which the exceptional F-degrees are 9 and 11 and every other
active degree is eight. In particular it does not close all of
surplus four, support 28, order 62, or Erdős #151.

The local proof structure is that of the checked
[support-29 degree-nine / degree-eleven pair](../erdos151-support29-nine-eleven-pair/PROOF.md).
The support size enters only the choice of the local atlas.
For support 28 use the [new scalar link cut](../erdos151-order62-support28-surplus-bound/PROOF.md)
and cut parameters `Delta=A−2(f−8)`, for surplus A=4.
The needed atlas sizes, after these parameters, are 7, 53, and
3,391 at degrees eight, nine, eleven. The seven ordinary rows
are the same as before. The degree-nine charts have at most
five highs and exactly one five-high type, the same C4 plus
isolated high slot. The attached checks test these prerequisites
literally. The larger exceptional atlas is not replaced by
the earlier one.

## Exact three-stage exclusion

At the two exceptional vertices e,f the adjacent case and
the nonadjacent cases with at most two shared high neighbors
are excluded by the ordinary bridge and parity argument of
the [prior proof](../erdos151-support29-nine-eleven-pair/PROOF.md#common-bridge-reduction).
This uses the ordinary slots and the two-exception hypothesis,
not the support size. Five shared highs are impossible: at e
the five-high template is forced, the shared set must have size
seven, and its two e-exclusive vertices would each be adjacent
to all five shared highs, exceeding codegree four. Thus the
number p of shared high neighbors is three or four, and at most
seven neighbors are shared in total.

1. Enumerate the two charts, their overlap subsets, and every
   induced adjacency isomorphism between those subsets. Existing
   tests at each matched ordinary vertex preserve the identities
   of both special spokes and their full neighbor sets,
   the known pair signs, and the bridge degree requirements.
   Count high and low edges and retain only possible values for
   the number q of ordinary vertices high to just one exception,
   r high to neither, D the number of double bridges, c the size
   of the overlap, H and L the high and low counts. The program
   indexes right overlap subsets by their induced-degree multiset.
   It also safely prunes before enumeration if q/2 exceeds the
   minimum of p and the number of edges among high slots in
   either chart: any double-bridge graph has degree at most two,
   is a subgraph of both high-induced charts, and has D≥q/2.
   Every accepted geometry has p=c=D=4, with the unique five-high
   type at the degree-nine exception. There are 681,354 completed
   overlap correspondences and 19,864 necessary placements with
   integer-case multiplicity.
2. The degree-nine center has exactly one high unique-side neighbor
   a. Every ordinary vertex high to f but not e needs its remaining
   high neighbor among a and the R vertices: two such f-high vertices
   cannot be joined by a high edge. Thus q−1≤1+2r; with q/2+r≤4
   this gives q≤4. Quotient overlap alignments by the C4 action
   extending to the five-high template, as in the prior proof.
   For each of the resulting 577 geometries, enumerate the
   four 2×2 cross matrices jointly and perform the relaxed exact
   chart extension at the observed ordinary endpoints. This
   gives 42 remaining placements, all in the single numeric row
   (p,q,r,D,c,H,L)=(4,4,2,4,4,16,16).
3. In this row all lows are distinct designated bridges. The
   written constraints established for that row in the earlier
   [terminal argument](../erdos151-support29-nine-eleven-pair/PROOF.md#stage-3-all-lows-are-bridges-finish-exact)
   depend only on the numeric row, the fixed degree-nine
   template, and the seven ordinary types. In particular
   f-exclusive ordinary vertices cannot be of type R, every
   cross matrix must be full, and a repeated opposite-pair has
   inconsistent high counts. The remaining independent endpoint
   extensions must use exactly two low a-edges, no low cross
   edge, and at most two ordinary R endpoints. The unchanged
   exact endpoint test retains zero matches.

Replay with `bash replay.sh`, with `DIRECT=1` to regenerate the
atlases also by the independent direct precoloring routine.
The script uses the sibling `erdos151-support28-surplus-two`
source packet for the underlying atlas code; override with
`PRIOR_DIR` if moved. This is a finite computer-assisted exclusion,
not Lean verification.
