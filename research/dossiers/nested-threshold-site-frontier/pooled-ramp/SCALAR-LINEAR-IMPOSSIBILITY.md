# Two symbols are necessary on every 151-position layout

**Status:** written proof, not yet independently reviewed or checked in Lean. The matching two-symbol construction is in [TWO-SYMBOL-LAYERED-DUAL.md](TWO-SYMBOL-LAYERED-DUAL.md). The lower bound is for scalar linear sharing of one field element over any field. The first proof treats the pinned layout. The final section handles every 151-position layout on 130 nonempty physical sites. This makes two the exact minimum of the *maximum* number of field symbols per slot. It does not cover nonlinear schemes, average width, worst-case bytes after an encryption envelope, or security of that envelope.

## Statement and dual model

The four domains have singleton site counts (27,27,27,28); the two-domain site multiplicities for 01,02,03,12,13,23 are (4,4,3,4,3,3). Sites contain no other coordinates. Assume perfect privacy for one full exposed domain plus any 63 sites, and recovery after any 38 site erasures or one full domain erasure plus any eight site erasures. The lower bound already follows from these requirements; it does not need the second perfect-privacy profile (two full domains plus 28 sites).

A scalar linear scheme is represented by a nonzero secret vector and one vector per slot. A coalition reconstructs iff its span contains the secret vector; otherwise it is perfectly private. Use the dual of this represented matroid, retaining the secret element distinguished. If the original representation has full-row-rank matrix M, a basis matrix for its nullspace represents the dual. For a participant set X, the dual rank formula gives
`r*(X+s)-r*(X)=1-(r(Y+s)-r(Y))`, where Y is the participant complement of X. Thus dual X reconstructs exactly when original Y is private. The secret is neither a loop nor a coloop (the empty set is private and the full set reconstructs), so its dual vector s is nonzero. We use only:

* Any union of at most 38 full physical sites is dual-private.
* Any full domain together with at most eight further full sites is dual-private.
* After omitting domain g, any set of exactly `130 - singletons(g) - 63` surviving sites with all their remaining slots is dual-qualified. This count is 39 for g=3 and 40 otherwise.

Subsets of private sets stay private. Denote the full span of the slots in domain h by V_h.

## The 39-dimensional core

After omitting domain 3 there are 90 single-coordinate sites, 30 in each of domains 0,1,2; call their set S. Every 39 of their vectors span s and every 38 fail to span s. Any 39 vectors from S are independent: a dependence would allow deletion of one without changing the span. Also their total span W has dimension exactly 39. If 40 independent vectors existed, the intersection of their 40 coordinate hyperplanes would be zero, yet each would contain s. In particular any 39 of S form a basis of W.

For h in {0,1,2}, let W_h be the span of its 30 vectors from S. Then V_h intersects W in exactly W_h: a larger intersection makes the image of W modulo V_h have dimension at most eight. The images of S span that quotient, so a choice of at most eight of those sites together with domain h would recover s. That contradicts dual privacy.

For g in {0,1,2}, let U_g be the span of all surviving single-coordinate sites after omitting g. Every 40 of their 93 vectors span s, so dim U_g is at most 40 by the same coordinate-hyperplane argument. At least 54 original singletons from domains other than g and 3 lie in S and in U_g. They contain a basis of W, so W is contained in U_g.

## The sharp nine-site test

Fix h in {0,1,2} and omit a different g in {0,1,2}. Observe the 38 sites of h and two further original singleton sites outside h and g, always taking all surviving slots at the selected sites. This qualified 40-site set contains the full domain h plus exactly nine additional vectors at different sites: four partner slots at the double sites shared with the remaining domain in {0,1,2}, three partner slots at double sites shared with 3, and the two further singletons. These nine vectors are independent modulo V_h. If they were dependent there would be a basis of at most eight among them, giving reconstruction from full h and at most eight further sites, forbidden. This works for either choice of g and for every h in {0,1,2}. In particular every double site has a two-dimensional span: its non-h slot is nonzero modulo V_h, and for the h slot one uses the same test with the other endpoint as h if it is in {0,1,2}. For an h3 site the h slot is instead nonzero because it belongs to S.

## The common extra dimension

At any double site, its plane cannot be contained in W. Otherwise choose any basis of W from 39 S sites avoiding that site. If the plane is two-dimensional then some two-coordinate minor of its basis matrix in these coordinates is nonzero. The 37 other S sites and the double site would span W and recover s, violating the 38-site privacy bound.

At a double site ij with i,j in {0,1,2}, its plane must meet W nontrivially. Otherwise 38 S sites plus this double site, omitting domain 3, do not recover s: the sum of their 38-dimensional span with a plane disjoint from W intersects W only in the 38-dimensional span. Qualification gives a contradiction. If one of the two slots lay in W, the plane would meet W in just that line. The slot then lies in W_i or W_j by the intersection equality. Choose the 38 S sites to contain that endpoint's 30 basis sites, again making reconstruction impossible. So both slots lie outside W. They belong respectively to U_j and U_i because each becomes the only coordinate at that site when the opposite domain is omitted. The nonzero intersection of their plane with W makes their images in the ambient quotient by W proportional. Thus U_i=U_j. All three pairs occur, so write U=U_0=U_1=U_2, of dimension 40; every slot lies in U (each singleton or half of a double survives as a singleton under a suitable omission from {0,1,2}, or already lies in W).

At an h3 double site the h slot lies in W, and the 3 slot lies outside W by the plane obstruction. In all cases the double-site plane P_x meets W in a line L_x.

## The common vector forced by privacy

Choose a nonzero quotient coordinate `q:U -> F` with kernel W. Each two-dimensional P_x cuts the affine slice q=1 in an affine line A_x of direction L_x. For any distinct double sites x,y, choose a basis of W from S excluding those sites. If the sum P_x+P_y intersected W in dimension at least three, a nonzero three-coordinate minor would let 36 of these basis sites, plus the two double sites, span a set containing W. That contradicts 38-site privacy. Therefore dim `(P_x+P_y) intersect W` is at most two. If L_x,L_y are distinct, representatives a,b in A_x,A_y satisfy `a-b in span(L_x,L_y)`, because this intersection already contains the two lines. This is exactly the assertion that A_x and A_y meet.

Take three anchor sites of type h3. Their L_x are three independent S lines (any three from S extend to a basis). Their affine lines meet pairwise and are concurrent: three pairwise distinct intersection points would put all three directions in the two-dimensional direction space of their affine triangle. Write t for the common point. For every other double site x, at least two anchor directions are independent modulo L_x, since the three anchor directions are independent. These two anchors each meet A_x. Two different intersection points would force L_x into the span of the two anchor directions, ruled out by independence modulo L_x. Thus A_x contains t. In particular t is in every double-site plane, and t is not zero since q(t)=1.

## Contradiction

For each h in {0,1,2}, take two double sites of one fixed type hj with j in {0,1,2} distinct from h. The sharp nine-site test proves their partner vectors independent modulo V_h, so the images of those two planes in U/V_h are distinct one-dimensional subspaces. Both contain the image of t. Consequently t belongs to V_h. This holds for all three h. Now at any site of type ij within {0,1,2}, the plane contains t. Its intersection with V_i is exactly the span of the i slot, since the j slot is nonzero modulo V_i by the nine-site test. Likewise its intersection with V_j is exactly the span of the j slot. Both spans must contain t, so the slots are proportional, contrary to the two-dimensional plane. This rules out every scalar linear scheme on the stated layout.

The obstruction is from the simultaneous 38-site and one-domain-plus-eight recovery requirements together with one-domain-plus-63 privacy. It uses no computational infeasibility assumption and no restriction to polynomial evaluations.

## Extension to every minimum-position layout

Consider any assignment of 151 distinct domain positions to 130 nonempty sites, at most one position from a given domain at each site. Multiple positions of the same domain at a site never help the covering requirements: if present, discard duplicate positions to get fewer than 151 distinct positions; the counting argument below already requires at least 151 distinct positions.

Covering necessity follows by transcript containment. With full domain g exposed and full distinct domain h erased, the physical union of the two remaining domains must meet at least 72 sites. Otherwise choose at most eight further erasures so that the rest of this union lies on at most 63 sites. The resulting guaranteed recovery transcript would then be known to the private exposure of g plus those 63 sites. Similarly, full domain g exposure versus 38 all-up erasures requires the union outside g to meet at least 102 sites. In particular each singleton count s_g is at most 28. Let S,D,T,Q count the sites involving respectively one, two, three, four distinct domains. Let k=D+2T+3Q be the excess positions above 130, so k<=21. A site contained in a particular pair of domains counts against that pair's limit of 130-72=58. Summed over pairs, this yields
`348 >= 3S+D = 390-2k+T+3Q >=348+T+3Q`.
Therefore k=21, T=Q=0 and all six pair inequalities are tight. Thus the double multiplicity is `D_ij=58-s_i-s_j` and the four singleton counts sum to 109. Their deficits from 28 sum to three, leaving only these sorted singleton multisets:
`(25,28,28,28), (26,27,28,28), (27,27,27,28)`.
The last is the layout already treated.

For either other multiset, select i,j with s_i=s_j=28. When g=i or g=j is omitted, there are exactly 90 effective singleton sites, because the count in each surviving h is `s_h+D_hg=58-s_g=30`. Any 39 of these singletons qualify; any 38 are private. The argument above gives a 39-dimensional core in each case. The two pools share the original singletons of the other two domains, at least 53 sites, so the two cores coincide in a single W. Both coordinates at any ij double site lie in W: each becomes an effective singleton after the other domain is omitted.

This site's plane is two-dimensional. To see why, omit a third domain g and fix h=i. The roster of h is `65-s_h=37` sites. Select that whole roster and `30-s_g` further original singletons outside h and g to reach the dual qualification threshold `67-s_g`. Beyond the h coordinates there are exactly `s_g-21` partner coordinates from the other two surviving domains, plus `30-s_g` new singleton coordinates, for nine additional vectors at distinct sites. As before, the nine must be independent modulo V_h by dual privacy of full h plus eight sites. The same calculation fixing h=j establishes the nonzero reverse endpoint. The ij plane therefore has dimension two and is contained in W. It contradicts 38-site dual privacy by the two-coordinate-minor argument above, applied to a basis chosen from either singleton pool and avoiding that site.

The pinned two-symbol construction meets the stronger two-profile exposure policy, so the minimum over all 151-position layouts, with that stronger policy or with just the one-domain profile, is exactly two for the maximum slot width in a scalar-secret linear scheme.
