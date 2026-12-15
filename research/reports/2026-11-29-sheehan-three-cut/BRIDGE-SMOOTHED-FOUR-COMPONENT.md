# An exact bridge-restricted four-component Sheehan stencil

## Main theorem (unbounded order, conditional geometry)

Let G be a finite simple quartic graph with displayed red Hamilton cycle H and blue complementary 2-factor consisting of exactly four cycles A,B,C,D. Suppose six consecutive red vertices have component types

    a, b1, c1, b2, c2, d    (A,B,C,B,C,D),

where B is the triangle b1,b2,b3 and c1c2 is a blue edge. Assume b3 lies outside the six-vertex window, with both its red neighbors also outside. Smooth b3 in both colors, preserving distinct labels: replace its red passage by a red cap e and its blue passage by a new blue cap g parallel to the old b1b2 blue edge. Delete the six window vertices from the smoothed graph. Let K be the remaining *actual vertex* graph, retaining e. **If e is a bridge of K, G has a second Hamilton cycle.**

This criterion is not just two-edge-cut interval replacement. The example below is 3-connected, has no contiguous red interval which is a nonempty proper union of blue components, and the remote third triangle vertex cannot be inserted through either other triangle vertex via one intervening red neighbor. This is an additional four-component condition; the full four-component case and Sheehan remain open.

## Reduction, labels and exact finite certificate

Number the 14 window ports by the groups

    012 | 34 | 56 | 78 | 9,10 | 11,12,13.

Port 0 is the red edge entering a from K; port 11 is the outgoing red edge at d. The other outer ports are blue. Within the window, retain the three blue edges as phantom paths connecting distinct port labels: (3,7) is the original b1b2 edge, (4,8) is the new g cap, and (5,9) is the c1c2 chord. The remaining eight real ports are 0,1,2,6,10,11,12,13. In the planted partition their matching is

    red: 0–11;
    blue: 1–2, 6–10, 12–13,

and the three phantom pairs are blue. These are the unique path pairings of the original cycle sides.

Any caping is a perfect matching T on all 14 port labels. Compose its edges with the three phantom paths. A dummy-only circuit or a real cap loop cannot contribute a Hamilton decomposition on K (K has at least three vertices); otherwise replace each composed path by its separately labelled effective edge. The resulting graph is quartic. A Hamilton decomposition of that graph induces two local spanning path covers in K, including singleton components for two incident ports on one vertex, plus the colored phantom paths. The local outside pairing Q respects the three phantom pairs. If a side has no real ports but spans K as one cycle, include that possibility; a disconnected side is not a decomposition. With e a bridge, a side cannot have a spanning cycle on K using e without a port.

Partition all real port labels by the component of K−e containing their actual vertex. In the planted partition the shore containing port 0 does not contain 11, and contains either both or neither of each of the three blue path pairs. Hence its mask is one of

    1, 7, 1089, 1095, 12289, 12295, 13377, 13383.

These are decimal bitmasks. In a physical host, masks 1 and 13383 are impossible: all actual K vertices lie on one of the three A/C/D blue paths, so both nonempty bridge shores contain at least one complete blue path pair. We keep those two degenerate masks in the independent abstract replay anyway. Exactly one real pair in any local outside matching crosses that partition: the unique local path using the bridge e. Its side determines the color ec of e. This is the crucial *nonlocal* constraint. For an arbitrary matching Q without the bridge constraint, the finite affine stencil can fail.

A state consists of Q and a side label for every pair in Q. A chosen side has a path cover across the original red six-vertex path precisely when its selected ports and a subset of the five red path edges make every window vertex degree two. The induced port matching must connect with its outside matching into a single cycle. This is checked for **either** side. A state is good if at least one side splices in this way and that side uses exactly one of the red cap e and the blue cap g; this last XOR is invariant under renaming the two sides.

For each of the eight shore masks, the included certificate gives a short list of perfect capings T with affine weights. Let T's seven cap edges be indexed 0,…,6, and c_i the color bit of cap i. A weight byte w denotes

    w[0] + Σ_{i=1}^6 w[i](c_i+c_0) + w[7](ec+c_0)   mod 2.

For each state and template, its contribution is the weight if the caping respects both sides and joins both local matchings into connected cycles; otherwise zero. Each weight is invariant under swapping side names. The exact finite checker establishes that the sum of weighted contributions is zero for every non-good state, and is one for the planted state, for every listed shore mask. The table uses respectively 18,6,3,6,17,9,12,6 templates. It covers 61,440 ordered-color states, including both side names, with 58,144 non-good states. The companion independent replay reconstructs red path covers by literally enumerating all 32 red edge selections rather than the forced-path recurrence used in Lean.

## Why this proves the graph theorem

For each capping the sum of its weighted Hamilton decompositions is even: the constant term is even total Hamilton-decomposition parity, and each color difference is the indicator of two marked edges on opposite Hamilton cycles. These are even by [Thomason 1978, Theorem 2.1](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), equivalently [Cameron–Edmonds, Corollaries 5.3–5.4](https://www.numdam.org/item/AIF_1999__49_3_815_0.pdf). If two cap labels compose into the same effective edge their difference is zero. The red e cap is a separate actual edge of K. Parallel effective caps remain separately labelled. Thus the aggregate weighted count is zero modulo two.

Expand it over actual local vertex-path partitions and phantom labels before summing the capings. On a non-good abstract state its coefficient is zero by the finite certificate. On a good state, a side splices to one Hamilton cycle of the smoothed graph using exactly one of e,g, so expand that cap to its original two-edge passage through b3. The other cap is unused; this gives a genuine Hamilton cycle of G. Under alleged uniqueness, that cycle must be H. The full local edge partition and matching are then fixed to the planted one (all phantom edges blue and e red), since the original H and complement fix every local edge label. Its coefficient is one, a contradiction. This proves the conditional theorem for arbitrary K, not just a bounded graph order.

## Independent literal graph and capping checks

Order 20, red numeric cycle, blue cyclic orders

    A: 0,6,8,10,12
    B: 1,3,14
    C: 2,4,15,17,19,16,18
    D: 5,7,9,11,13.

The window is 0…5 and b3=14; e=13–15 is a bridge after the smooth/delete operation. The real shore at 0 contains the C path (mask 1089). All 190 two-vertex deletions are connected, but 8 triple cuts exist. No proper nonempty union of complementary components forms a red interval. The remote vertex 14 is not distance two along H from 1 or 3. Literal original enumeration counts 1,266 Hamilton cycles. Among the three certified capings, one has a forbidden effective loop; the other two have 32 unordered Hamilton decompositions, 16 with weight one. Directly expanding the weighted local cycles and exactly-one-cap condition gives 8 lifted cycles, including the alternative with edge set

    6–7,7–8,8–9,9–10,10–11,11–12,12–13,
    15–16,17–18,17–19,16–18,13–14,14–15,0–19,
    5–6,0–1,1–2,2–3,3–4,4–5.

It uses only actual graph edges and visits all vertices once.

## Why an unconditioned affine stencil is not enough

The separate anchored six-port block is an exact reusable local result. Label left chain end 0, first vertex ports 1,2, second vertex ports 3,4, right chain end 5. Let P be an already distinguished side. Use the following five capings, with weights equal to the indicated sum of P-membership bits:

    03|15|24   : P03
    04|13|25   : P25
    04|15|23   : P04+P15
    05|13|24   : P13+P24
    05|14|23   : P05+P14+P23.

The kernel-checked 120-state enumeration proves zero total coefficient whenever P cannot splice through the two original red-path vertices. In the planted state P={0,5}, outside pairings P:05 and other:12|34, the coefficient is one, merging two other-side components. This permits a further merge when a side is already anchored. It does not compose for free with the earlier three-component outer alignment weight: their product is not necessarily affine.

The independent barrier certificate uses the six-red-vertex window with two outer 3-port groups and four 2-port groups, without phantom or bridge restrictions. Across **all 135** choices of independent outer cyclic rotations and arbitrary central six-port matchings, give each caping its own arbitrary affine color weight (945 scalar coordinates). A concrete XOR of 380 nonspliceable-state rows equals the nonzero planted row for component arrangement A,B,B,C,C,D (red pair 0–11; blue 1–2,3–5,4–6,7–9,8–10,12–13). The replay reconstructs every row and verifies this identity independently. Therefore no solution using that particular unrestricted family can isolate its plant. This is an exact finite linear-method obstruction, not a counterexample to Sheehan or a barrier for all possible capings or nonlocal constraints. The bridge-restricted positive theorem above shows a way to overcome an obstruction with genuine outside geometry.

## Verification and source status

The finite positive bridge coefficients are reproduced and exhaustively checked by the companion JS, both side names, and the literal graph caping/lift. All six physically possible shore cases pass Lean kernel checking (`BridgeThreePort.lean`), including the zero-on-bad and plant-one theorem for each. The Lean checker keeps 64 colorings per matching (the last matching-pair color fixed to zero). The other 64 are their side swaps; the weight uses only color differences and a constant, connectedness interchanges the two sides, and goodness is invariant. An earlier full 128-color Lean run also passed mask 7. The two physically impossible masks remain exhaustively checked in the independent JS. The anchored six-port Lean facts also pass; the full graph-to-port reduction, bridge lemma and global parity argument are written, not end-to-end Lean formalized. The independently checked outer row-span certificate is JS, not Lean. The latest degree-bound paper remains Liu–Liu–Ning [arXiv:2611.06985v1](https://arxiv.org/html/2611.06985v1), using stable transversals; the attempted k=15 envelope did not yield an improved degree bound. Primary-source searches did not locate this exact bridge/triangle motif theorem, but genuine Google access was unavailable. No priority or conjecture-resolution claim.
