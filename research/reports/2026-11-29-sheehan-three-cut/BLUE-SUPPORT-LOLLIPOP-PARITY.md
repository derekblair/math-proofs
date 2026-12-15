# Blue-support lollipop parity over all deleted subsets

This is a nonlocal necessary condition for uniqueness and sufficient odd-count certificate for an alternate protected Hamilton cycle, without any restriction on the selected red cuts or on a family of disjoint alternating circuits. It does not establish that any odd-count certificate always exists.

Let a simple quartic graph have red Hamilton cycle H and blue complementary 2-factor F. Fix one orientation s→t of a red edge e. For a spanning Hamilton path P beginning with s,t, write S(P) for its blue edge set and v(P) for its terminal vertex. Every Hamilton cycle containing e gives exactly one orientation/order with first edge s→t. All counts below are modulo two.

## Rotation parity and coefficient extraction

Following [A. G. Thomason's lollipop argument, Annals of Discrete Mathematics 3 (1978), pp. 260–261](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), in any graph G' obtained by deleting blue edges, form the graph of all Hamilton paths with fixed first edge s,t. Rotate at the terminal vertex v about any of its neighbors except s and its predecessor. The rotation keeps the first edge and is an involution, so the rotation graph is undirected, with degree deg_G'(v)−1−1_{sv is an edge of G'}. Distinct eligible pivots give distinct rotations. Consequently the sum of 1+deg_G'(v) over all such paths equals the number of closable paths, hence the number of Hamilton cycles containing e.

Use a Boolean bit y_f indicating retention of each blue edge. The paths present in a retained graph are exactly those whose support monomial ∏_{f∈S(P)} y_f evaluates to 1. As the starting graph is quartic, its even-terminal flag at v is 1+Σ_{f∈δ_F(v)}(1+y_f). Multiplying by a path monomial, all terms (1+y_f) with f already in S(P) disappear because y_f(1+y_f)=0 as a Boolean function. The resulting expression is multilinear, as is the cycle-support generating polynomial. Multilinear coefficients are uniquely determined by evaluations on the Boolean cube (triangular inclusion transform). This proves the formal polynomial identity over F₂ between the Hamilton-cycle support polynomial and the sum of path terms
`monomial S(P) · [1 + Σ_{f∈δ_F(v)\S(P)} (1+y_f)]`.

Because F has degree two and a terminal path uses exactly one terminal edge, the remaining constant term is 1 if its final edge is red and 0 if its final edge is blue.

**Exact-support identity.** For every blue edge set S, the parity of Hamilton cycles containing e with blue support precisely S is the sum of:
1. Hamilton paths starting s→t with blue support precisely S whose final edge is red;
2. Hamilton paths starting s→t whose blue support is S with one edge f removed, where f is incident to their terminal vertex.

**Containment identity (arbitrary Q).** Alternatively put a deletion bit x_f on the edges of any prescribed Q⊆F (and keep all other edges). The coefficient of ∏_{f∈Q}x_f on the cycle side counts cycles containing e and Q. On the path side the survival factor is ∏_{f∈S(P)∩Q}(1+x_f), times a linear terminal flag. Terms where a flag edge belongs to S(P) disappear. Therefore the parity is the sum over paths containing all Q, plus paths missing exactly one Q edge, incident to the terminal vertex. This does not require Q to be a matching. An odd such sum for any nonempty Q supplies a protected second Hamilton cycle in the original graph.

## Consequences of long forced blue segments

For any proper blue component C, every Hamilton path traversing C in a final consecutive segment, visiting all its vertices via its blue edges, has even count in aggregate with any fixed normalized first edge s→t and any prescribed **exact blue support elsewhere**. To see this take Q=E(C)∪Q' for any subset Q' on other blue components. No Hamilton cycle containing e can contain an entire proper blue cycle C. No Hamilton path can contain its entire cycle either. The only possible contributing path misses exactly one edge of C incident to the terminal vertex, traverses the remaining C path as its full terminal segment, and contains Q'. The parity is zero for all Q'; Boolean inclusion inversion gives zero for each exact support outside C. This is an obstruction to forcing a uniquely determined terminal blue segment even after other blue edges are prescribed.

If Q is a blue linear forest (including isolated vertices, with h total spanning path blocks), the containment test can be computed without enumerating unrestricted Hamilton paths. For the all-Q clause orient and arrange its h path blocks, testing bridge edges and the initial edge. For the almost-Q clause try the single missing edge f, split that block into two, and orient/arrange the resulting h+1 blocks; require f absent and the terminal incident to f. Each oriented ordered expansion gives a unique path except that singleton block orientations must be counted once. This gives a finite exact forced-segment test in O(poly(n)·2^(h+1)·(h+1)!) time, useful for small h but not a uniform polynomial bound.

## Exact independent literal replay

Fixture n=12, red numeric, blue cycles (0,8,4),(2,6,10),(7,1,5,3,9,11). Anchor 11→0 and enumerate 204 Hamilton paths. The companion V8 replay verifies both identities on all 4096 blue masks independently of rotation construction. Sample odd witness implies one anchored Hamilton cycle containing
Q={(8,4),(4,0),(2,6),(6,10),(7,1),(1,5),(5,3),(9,11)}.
No anchored path contains all Q; exactly one, (11,0,4,8,7,1,5,3,2,6,10,9), misses the single terminal edge (9,11). Its closure is the actual Hamilton cycle in this example. Independent retention-space replay covered 26 fixtures, 2,035 rooted paths, 44,288 exact coefficients, and 1,664 retained-edge subsets. The general theorem and coefficient extraction are written, not Lean formalized. No priority or Sheehan solution asserted.
