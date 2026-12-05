# Two-even-port path parity and matched regularization

2026-12-05. Written consequences and exact certificates toward Sheehan, not a proof of the conjecture or a priority claim.

## Endpoint path parity, including non-unique instances

Let K be a simple graph on at least four vertices with exactly two even-degree vertices u,v; it has a Hamilton cycle. Let P be its unoriented spanning u-v paths, each counted once. For an original edge e let P_e and C_e count paths and Hamilton cycles through e. Then

    |P| = 0 (mod 2), and P_e = C_e (mod 2) for every e of K.

Add a new degree-two vertex z with edges uz,zv. The odd vertex set of the resulting simple graph is exactly the original vertex set. Its cycles through all odd vertices are exactly the Hamilton cycles of K and the cycles obtained from P by closing with u-z-v, disjointly. Apply [Cameron–Thomassen](https://doi.org/10.1016/j.jctb.2019.12.003) with marks uz and e respectively. This avoids assumptions about parallel edges, including when uv is already present.

Two consequences when every vertex except u,v has degree three:

* If K has unique Hamilton cycle H, any edge off H incident to an ordinary vertex lies in at least two elements of P. Otherwise both H edges at that ordinary vertex are in every P, giving even usages despite the parity identity. If u,v have degree four and are nonadjacent, each endpoint therefore has two edges used positive even times and two used odd times. It follows that |P|>=6. No tightness claim is made. If H uses uv, then C_uv cannot be odd since no spanning u-v path uses the endpoint edge uv.
* For an ordinary common neighbor w, every spanning u-v path uses exactly one of uw,vw: zero leaves degree at most one at w, and using both makes the entire path have just three vertices. Thus C_uw = C_vw (mod 2), unconditionally. A unique H cannot use exactly one, while it cannot omit both at cubic w either. The only allowed common neighbor of u,v in a uniquely Hamiltonian K is the possible one between them consecutively on H. More generally, the number of clean Hamilton cycles using exactly one of the two edges is even, so a planted mixed pair forces another one in K itself.

## Implications for quartic complements

Given H in a quartic G, delete a maximum matching D of the complementary 2-factor, using a perfect matching in each even component and exposing one freely chosen vertex in each odd component. K=G-D is cubic except for the exposed vertices, which have degree four. With exactly two odd components, their arbitrary exposed vertices u,v give the preceding incidence and endpoint constraints under hypothetical uniqueness. A red edge connecting the two odd components already rules out uniqueness using co-exposure of its endpoints (known adjacent odd-component situation, not claimed as new). The common-neighbor parity argument is a stronger literal signature in K, but is not asserted to resolve the separated two-odd case with arbitrarily many additional even components.

For any number of exposed vertices in K, write R for its ordinary degree-three vertices. For each nonedge ab of K within R give it weight w(ab)=the number of spanning a-b paths in K. For any simple quartic completion K+M on the same vertices, M is a perfect matching on R using nonedges of K. Then exactly sum_{ab in M} w(ab) Hamilton cycles use exactly one newly added edge: removing that edge is a bijection to the corresponding spanning paths. Consequently a uniquely Hamiltonian G requires the deleted matching D to be a perfect matching of weight zero. Proving no zero-weight completion matching for a residual family suffices; conversely zero cost does not preclude cycles using multiple added edges. When available, a checkable dual certificate consists of integer port potentials f with f(a)+f(b)<=2w(ab) for each legal pair, giving lower bound (sum_R f)/2 in every completion.

## Royle's 18-vertex fixture: at least 39 cycles in any quartic completion

The 18-vertex uniquely Hamiltonian graph is due to Gordon Royle; see [Goedgebeur, Meersman and Zamfirescu, Figure 1a and Theorem 3.2](https://arxiv.org/pdf/1812.05650), and [Royle's account of the two Petersen-minus-vertex construction](https://mathoverflow.net/questions/255784/what-is-the-smallest-uniquely-hamiltonian-graph-with-minimum-degree-at-least-3). The replay reconstructs a representative by exhaustive labeled four-edge gluings of those two pieces, using the published uniqueness of the order-18 isomorphism type only for the attribution, not for the computed fixture. It finds 144 compatible labeled gluings (not isomorphism classes) among 1,908, each with ten paths between the degree-four ports. The Lean fixture explicitly enumerates its unique cycle (two orientations) and ten port paths.

In increasing order on ordinary vertices 0,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17, dual potentials are (0,8,4,0,2,10,8,6) twice. Their sum is 76. Among the 100 admissible unordered pairs, 3 have zero weight; every pair inequality is checked. Thus **every simple quartic completion of this fixture has at least 39 Hamilton cycles**, one clean and at least 38 with exactly one new edge. The matching (0,9),(2,16),(3,4),(5,12),(6,15),(7,11),(8,17),(13,14) attains exactly 38 *single-new-edge* cycles; its full Hamilton count is 1,409, so 39 is not claimed optimal for the full count.

## Verification and next target

Run `node two-even-port-replay.cjs` and `lean TwoEvenPort.lean`. Two exact path enumerators (literal DFS with incidence tallies and memoized subset-state recurrence) agree on the 100 Royle legal pairs; an exact weighted matching DP and an independently constructed assignment dual both give 38. Separate red/blue replays tested 501 literal fixtures, 10,572 original-edge parity entries, 512 common-neighbor equalities, and 72 explicit closures. The random fixtures had no unique member and are not a census or a novelty argument. Lean checks four arithmetic lemmas and eight finite fixture statements, including explicit distinct path witnesses for all 100 dual constraints; the general graph bijections, external parity theorem and regularization argument remain written mathematics.

The [Left to Solve target](https://lefttosolve.com/p/LovaszPlummerConjecture.sheehan_conjecture) and its open R2 step were read for scope. R2 retains disconnected chord factor, no two-chord reversal, and a restriction on cuts of size at most four. No claim is made that the present reduction resolves R2.

The next question is whether the zero-weight completion matching forces a two-edge or larger closing system after a suitable choice of D. The current result does not prove that, nor does it settle Sheehan. Primary-literature recheck also included [Entringer–Swart](https://www.sciencedirect.com/science/article/pii/0095895680900878), the [Hamiltonian-cycle enumeration paper](https://doi.org/10.1090/MCOM/3465), [Brinkmann–De Pauw](https://arxiv.org/abs/2304.08946), and [Thomason's decomposition parity](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf). Indexed research was accessible; direct Google search did not load, so no priority conclusion was drawn.
