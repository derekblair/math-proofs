# Forced-edge parity in the three-odd complementary-cycle case

Let the quartic simple graph have a fixed Hamilton cycle R and its edge-disjoint green 2-factor, here exactly three odd green cycles. For a red crossing uv, expose its two endpoints via the unique near-perfect green matchings on their respective cycles. On the remaining cycle, independently expose a vertex z. Write H_z for R plus the three near-perfect matchings.

The only parity theorem used is [Cameron–Thomassen, *Cycles containing all the odd-degree vertices*, JCTB 141 (2020), 19–26](https://orbit.dtu.dk/en/publications/cycles-containing-all-the-odd-degree-vertices/): in any graph with an odd-degree vertex, the number of cycles containing a specified edge and every odd-degree vertex is even. All cycle counts below count undirected cycles; a fixed edge is oriented solely to enumerate each cycle once.

## Single deletion

In H_z exactly u,v,z have degree two, and all other vertices have degree three. The protected edge uv requires u,v, so odd-vertex coverage forces just the full graph or the graph minus z. Therefore

`h(H_z;uv) ≡ h(H_z−z;uv) (mod 2)`.

A proof that H_z−z has no Hamilton cycle through uv, or any certified even count, gives a full-order alternate through uv since R is already one. To certify zero without full enumeration, start with uv required. At each vertex, require its two remaining edges if there are exactly two, or discard all other incident edges once two are required. Less than two available, more than two required, or any proper closed component of required edges are contradictions. When z is not red-adjacent to u or v, its red neighbors are degree two after deletion; if it is, one neighbor is degree one, an even simpler sufficient case.

An exact no-matched-interval example: R=(0,3,14,11,5,8,13,10,12,1,4,7,9,6,2), the three green cycles are (0,1,2,3,4), (5,6,7,8,9), (10,11,12,13,14), and (u,v,z)=(3,14,7). The three near-matchings are {04,12}, {56,89}, {10–11,12–13}, with labels 10+ written as whole numbers. In H_7−7 requiring 3–14 forces (through red degree two) 0–3 and 11–14; degrees at 4 and 9 force 0–4,1–4,6–9,8–9. The full closed required cycle then follows: 0,3,14,11,5,8,9,6,2,1,4,0. Precisely, saturated 0 excludes 0–2, forcing 2–1,2–6; saturated 6 excludes 6–5, forcing 5–8,5–11. The proper subtour leaves 10,12,13 unused. Independent exact enumeration gives full count 6 and deleted count 0. No proper even cyclic red interval admits a green perfect matching, by enumerating all 15 starts and seven even lengths in the replay; this is not a strength claim over every other existing method.

## Adjacent-phase union and strict two-phase gain

Let z,y,z' be consecutive on the third green cycle. The near-matchings exposing z and z' differ exactly by deleting yz' and inserting yz; the remaining matched edges agree (read from the next vertex after an exposure and pair consecutively). For K=H_z ∪ H_z', the even vertices are u,v (degree two) and y (degree four); z,z' and all else are odd (degree three). Mark green yz, so y cannot be omitted. Degree two at u and v and red adjacency uv force u and v to occur together on a covered cycle: if either is present then uv is one of its required two incident edges and supplies the other. Thus

`h(K;yz) ≡ h(K−{u,v};yz) (mod 2)`.

Here h(K;yz) counts full cycles; every one of them also contains uv. If the smaller count is odd, a full-order alternate using green yz exists, with no single-fiber parity conclusion needed. If H_z' has only R through uv, any such alternate also uses yz', because otherwise it would lie wholly in H_z'. It therefore appears in neither single fiber. Checking both single fibers are unique strengthens that comparison symmetrically.

Two all-odd seeds (existing data) have this strict property. Use the green triangles A=(0,2,4), B=(7,9,11), red edge 4–5, and third-cycle table exchanges only on B with (z,y,z')=(7,9,11).
* Order 17: R=(0,1,…,16), C=(1,6,16,14,12,5,10,15,8,3,13).
* Order 19: R=(0,1,…,13,17,18,14,15,16), C=(3,14,8,15,10,6,17,12,18,16,5,1,13).

The ordered quadruple (individual counts at z and z', full marked union count, deleted-core marked union count) is exactly (1,1,1,1) and (1,1,1,3), respectively. In particular the only full marked union cycle uses both green switches. One direct 17-vertex witness is (9,7,8,3,4,5,6,16,0,2,1,13,12,14,15,10,11); the unique deleted-core witness is (9,7,6,16,15,10,11,12,14,13,1,0,2,3,8), closing back at 9 in both cases. The full 19-vertex witness is (9,7,8,15,16,0,2,1,13,12,17,18,14,3,4,5,6,10,11).

### Arbitrarily large strict witnesses

Apply the existing five-vertex transparent splice at w=14 on the long green cycle C. In red order replace w by T=(t0,t1,t2,t3,t4) with t0=w and four fresh vertices; in green order replace w by (t1,t3,t0,t4,t2). The outside ports are the two former red edges at w attached to t0,t4, and the one former selected green matching edge at w attached at t1 or t2 according to which local phase applies. All three ports are present in each of H_z, H_z', K, and K−{4,5}: the substitutions concern only C, while the phase switch concerns B. The common exposure on C is 5, not w. All three ports have outer endpoints outside {4,5}: in the order-17 seed the two red neighbors are 13,15, and the chosen green partner is 12; in the order-19 seed they are 18,15 with chosen green partner 3.

For each of the two green phases, exactly one spanning path in the block uses each of the three port pairs; the explicit local edge/path check is integrated in the independent replay. A full cycle, including one in the deleted core, must use two of the three ports by cut parity and connectivity. Contract its unique local spanning path back to w. Conversely, expand the two incidences at w to the unique local spanning path. The deleted vertices and both specified edges are outside this block, so contraction and expansion preserve them. This gives a bijection separately for all four counts, not just parity. After any splice t0 still has both red neighbors on C and its selected green neighbor survives deletion of {4,5}; all chosen endpoints and switched triangle are unchanged. Apply inductively in steps of four. The existing all-odd splice proof simultaneously preserves every prior fiber, since no red crossing or possible exposure is created in the block. Thus every odd order ≥17 admits an all-odd instance with a strict two-phase gain for this fixed pair of exposures. The underlying examples may have matched red intervals; the rigorous separation is between these two single fibers and their union, not a blanket novelty/independence assertion.

## A prescribed union can still be unique

At order 13, take red order (0,1,…,12) and green cycles (0,2,4), (1,7,10), (3,5,8,12,6,11,9). For red crossing 4–5, the three unions centered at 1, 7 and 10 on the third cycle have full Hamilton counts 1, 3 and 2 respectively. Thus an arbitrary choice of adjacent exposures is not a sufficient certificate, even when the remaining cycle is a triangle. Another choice works in this same graph. The exact three integer counts have a Lean kernel witness and a separate literal replay.

## Verification boundary

A standalone Python replay independently enumerates marked adjacency traversals, all selected comparisons across the four old seeds, the 15-vertex local propagation/no-interval fixture, and multiple splice lengths. A separate pinned Lean kernel computation checks both base quadruples, without native computation or admission. The graph parity identities, force rules, and unbounded splice theorem above are written proofs; the Lean arithmetic is not a formalization of Cameron–Thomassen or of general splice semantics.


The parity deletion and green-edge criteria came from an interactive Gemini 4 Neon xhigh research pass and were independently rederived. Run `python3 sheehan-ct-forced-replay.py` here and `lake env bash <this-directory>/verify-lean.sh` from the repository Mathlib checkout. Indexed primary literature was checked again; direct Google results were unavailable. No priority or full-conjecture claim.
