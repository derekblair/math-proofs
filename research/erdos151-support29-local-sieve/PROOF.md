# Order 62, support 29: exact local reduction, not full exclusion

Let G be K4-free on 62 vertices with maximum degree at most 12. Select an edge-minimal triangle-Ramsey subgraph F with active support S of size 29. Assume G has no 13-set avoiding all G-triangles and all lone G-edges. Write f=d_F and A=Σ_S(f−8). Then:

* A is 2, 4 or 6. At a unique exceptional vertex f>8, only f=10 with every F-edge of codegree three remains possible. Its cubic link is one of four explicit types.
* Every degree-eight F-link is one of seven explicit types. It has zero or two high (degree-four) slots. Two highs are nonadjacent, have exactly two common neighbors which are both low (degree-two), and their neighbor union is all six other slots. Every high sees at least two lows; if it sees four, the link has six lows and two highs. The only cubic type is Wagner.
* For an inactive center b, an independent four-set of nonlone neighbors is impossible if all four are active (any A), if at least one is active and A≥2, or if A≥6 (even if no wing is active). Thus at A≥2 any ambient codegree-four edge with an inactive endpoint has only inactive common neighbors; at A≥6 no such edge exists.

This is written graph theory plus a deterministic exact local census. It is not full support29 exclusion, much less the full order62 theorem or end-to-end Lean.

## Inherited setup and scalar cut

Use the immediately preceding support30 result and [earlier reductions](https://github.com/derekblair/math-proofs/pull/179); immutable prior packet erdos151-support30-five-link-types.tar.gz, SHA-256 413bddeec4c96aa224964160d0e27fa85523c7a1cd8ec0ca78bb5c21b0fc289a (proof SHA-256 26e2c454f802b53e4c66aeda66574d40023697a950e94482977995fa3ac0d991). This packet regenerates its own census. Inputs include [minimum degree8, F-edge codegree≥2, and Seymour T≥|E(F)|, documented at order63](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-order63-complete/README.md), the [corrected noncolorable R53 branch](https://github.com/derekblair/math-proofs/blob/362452f6a6883cd7ff13c15027669ff7fb209ece/research/erdos151-corrected-finite-band/repair53/PROOF.md#branch-coverage-at-n53), and [Goedgebeur–Radziszowski Table 7](https://arxiv.org/pdf/1210.5826). No assumed exact R(3,11) or R(3,12).

Every retained active vertex is a mark: residual lone degree l≤4. With k marks write h=15−d_Q−l and H=Σh; E is the sum of two augmented color edge counts. In the residual R53 case without an ambient-free12 the inherited inequalities give
~~~
2E ≤ 1166−7k−H,
17k+7H+Σ designated bonuses ≤ 33E−15794.
~~~
Safe bonus for h≥j, j=0..9, is (0,0,3,6,12,18,25,32,43,54). Each augmented color has degree≥3 by the complement-of-neighborhood argument using R(3,11)≤50; hence h≤9. R54 needs only k≥21 marks.

If any ambient center b has five independent nonlone neighbors, delete b and its other neighbors, costing at most eight. Pad to 54 preserving those neighbors; at least 29−8=21 marks remain, and the residual set extends by b. Therefore ambient links are triangle-free and their nonisolated parts have independence and maximum degree at most four. Any independent J4 of nonlone neighbors of a center with d_G≤11 works by the same R54 argument, with no activity condition on those wings. Thus only d_G=12 needs an R53 cut. To represent a smaller link with no legal J4 pad by inactive isolated positions.

At an active b write W=N_F(b), s=f(b)−8, Δ=A−2s. For four **active** independent nonlone wings J, delete b and its other neighbors, and let p be erased actives and k=29−p. Let K count ambient link edges from J to erased active neighbors; M sum 4 minus ambient link degree at each erased active neighbor, plus both incidences of each known nonF ambient edge between two erased W slots. Let i_w count known nonF link losses at wing w: either to an erased inactive neighbor or between two W slots not joined in the true F-link. Put I=Σ i_w, c_w=ambient link degree. Then
~~~
H ≥ 5p−33+K+M+2I+Δ,
h(w) ≥ c_w+i_w+[w not in W].
~~~
Indeed the internal erased F-edge count is at most f−4+t+(4(p−1)−K−M)/2, t=|J−W|. Sum erased F-degrees to bound lost-to-kept F-edges. For a retained active u losing x_F F-edges and i known nonF/nonlone edges, h(u)≥f(u)−9+x_F+2i; the +2t from the t known nonF lost spokes cancels the term t in erased F-edges. The per-wing bound counts loss of b and all c_w common neighbors, together with the improved bound on its lone degree. The checker takes the max of the total bound and the sum of wing lower bounds, then uses the monotone bonuses separately.

## Local replay and global reductions

The code builds the atlas of triangle-free α≤4 graphs by one-vertex extension, trying every independent new neighborhood of size at most four, rejecting degree overflow and independent five-sets. Stable color refinement is only an isomorphism bucket; bijective adjacency verification is used before any merge. Each ambient nonisolated link is one generated graph, padded up to twelve slots, and all F-neighbor and active masks are enumerated. The true F-link is any spanning subgraph on W of minimum degree≥2. It must admit a precoloring of its edges that cannot extend to colors on the original spokes, since F−b is colorable and F is not. The program independently tries all edge precolorings modulo global reversal, using a direct exact endpoint-spoke check. Any nonextendible precoloring of the true link extends arbitrarily to one of its ambient supergraph, so both this and the preliminary scalar sieve are safe.

The refined scan starts at the least permissible Δ for f=8,9,10,11,12 respectively 0,0,−2,−2,−4 (A even and A≥f−8). For a potential chart surviving there, it computes a sufficient threshold by trying increasing integer Δ (monotone). No cut can occur at a chart without legal J; this infinity case can occur at f=8 only because R(3,4)=9. The universal sufficient Δ values at f=9,10,11,12 are 5,3,3,4. At A≥10 these exclude f=9,10,11; if all exceptions are f=12 then A is a multiple of four so A≥12, which is also excluded. Thus A≤8. At A=8 the thresholds again exclude f=9,10,11, leaving two f=12 vertices. The scan finds no f8 link with a high at Δ=8, but every f12 link at Δ=0 has at least four highs, impossible with at most one exceptional neighbor.

At A=0 every vertex has f8. Call F-edges low/middle/high as their codegrees are 2/3/4. If L and H_c count the low and high edges, then H_c≥L by Seymour. Counting high-low link adjacencies gives 4H_c≤4L, hence equality and every high slot sees exactly two lows and every low sees two highs. A triangle containing a low then has exactly one low and two highs. For a high edge the two endpoint counts give four distinct such triangles (no triangle has two lows), using its whole codegree. Color lows red, highs blue, and color the middle-only subgraph by minimality. If any low/high exists this contradicts minimality; otherwise all links are cubic and thus Wagner. The [pinned locally-Wagner atlas](https://github.com/pw/erdosproblemaday-verification/blob/e1a026a6425519b3bad53a1735df0af36dbca95e/151/k10b/locally/locally.py) already rules out a connected locally-Wagner minimal triangle-Ramsey F of this order. That inherited classification is not rerun by this packet.

For a unique exceptional b, f=10 or 12 by parity. Let h_b count its high spokes and B count low F-edges between its high neighbors. At ordinary centers the two high slots cannot be adjacent. The number of high-low link adjacencies is at least 4H_c−2h_b, and at most 2L+B: each low edge supplies two triangles, each with at most one high-low incidence unless there are two high spokes meeting at b. Hence 2H_c≤2h_b+B. Each high neighbor of b is ordinary and has one further high edge; they are all different because a high edge joining two such neighbors would create an all-high triangle, impossible at either ordinary vertex. Thus H_c≥2h_b, and B≤2h_b by max link degree four. All inequalities are equalities. If h_b>0 every high slot at b must have four high-slot neighbors joined by low F-edges. From each corresponding ordinary vertex, that forces its b-slot to see four low slots, hence a local deficit 6−2=4 of lows versus highs. All other ordinary deficits are nonnegative and b contributes at least −h_b, so the total deficit is at least 3h_b>0, contradicting L≤H_c. Therefore h_b=0 and the same inequalities force H_c=L=0. The scan finds no cubic f12 at Δ=−4 and exactly four cubic f10 types at Δ=−2. The latter is still open.

Remaining possible sorted positive excess rosters before further exceptional-center coupling:
~~~
A=2: (1,1), plus (2) only with all codegrees three.
A=4: (1,1,1,1), (1,1,2), (1,3), (2,2).
A=6: (1,1,1,1,1,1), (1,1,1,1,2), (1,1,1,3), (1,1,2,2),
     (1,1,4), (1,2,3), (2,2,2), (2,4), (3,3).
~~~
The checker additionally proves that a degree-eight vertex with a high at A≥6 has its true F-link equal to its ambient nonisolated link, and its other four G-neighbors inactive and isolated in the link. Thus all ambient triangles through it are F-triangles and all its active G-neighbors are its F-neighbors.

## Exterior anchor: inactive wings permitted

Let b be inactive and J any legal four nonlone wings; j=|J∩S| and p counts erased actives. Let K count **all** ambient link incidences from J to erased active neighbors, M sum their ambient link degree deficits from four, and I count only link edges from active wings to erased inactive slots. No F-edge uses b and the internal erased F-edge count is ≤(4p−K−M)/2. The K incidences cannot be internal, even when a kept wing is inactive. Each active wing loses its known nonF/nonlone spoke to b and its known nonF link losses counted in I. Thus
~~~
H ≥ 5p−29+2j+K+M+2I+A,
h(w) ≥ c_w+i_w+1 for active wings w.
~~~
An inactive wing yields no marked bonus. Every neighbor of a wing in the link really is erased since J is independent. The independent census over 3,854,336 eligible (ambient link, active mask) placements finds the maximum sufficient A, grouped by largest attainable j=0,1,2,3,4, to be respectively (6,1,0,0,0). Each threshold asserts existence of a winning cut, not necessarily with its own j achieving that largest value. The four common neighbors of an ambient codegree-four edge form an independent nonlone four-set at either endpoint, proving both inactive-edge consequences.

## Replay

In an empty unpack directory use bash replay.sh. It checks all source hashes and recreates the deterministic log with Node and GNU coreutils only. No internet or generated graph data required; predecessor scalar inputs and the proof above are separate from the finite check.
