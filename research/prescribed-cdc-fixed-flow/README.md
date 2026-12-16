# What the ordinary CDC proof does and does not prescribe

This packet gives an exact fixed-flow extension test for an avatar of the ordinary cycle-double-cover construction, a classification when the fixed flow on the complement has binary rank two, and two small method-level obstructions. **Neither obstruction refutes the prescribed cycle-double-cover conjecture.** They refute universal claims about retaining a *preselected flow* in that construction. The seed graph in the first obstruction has a valid positive control for a different flow.

**Problem status.** The [original Open Problem Garden statement](https://openproblemgarden.org/op/cycle_double_covers_containing_predefined_2_regular_subgraphs) asks for every circuit of a prescribed 2-regular subgraph S in a 2-connected cubic graph G, assuming H = G − E(S) connected. The [ordinary CDC proof in Oum's exposition](https://arxiv.org/html/2607.16356v3), especially §§5–7, does not assert that property. [Hoffmann-Ostenhof, Zhang and Zhang](https://arxiv.org/html/1711.10614) prove the spanning-tree complement case with at most three prescribed components (Theorem 3.6) and the contraction 4-flow case (Theorem 3.1). [Li, Hao, Luo and Zhang, Discrete Mathematics 348 (2025), 114515](https://www.sciencedirect.com/science/article/pii/S0012365X25001232) extend the range via a bounded cycle-space-rank and component-count hypothesis. The available primary sources were checked, but no complete solution or refutation of the original prescribed conjecture was located. The new claims here are fixed-flow distinctions, not those previously established existence cases.

## Exact fixed-flow criterion

Use loopless cubic graphs; parallel edges with separate incidence IDs may be allowed. In a fixed nowhere-zero flow phi taking values in F2 cubed, the three values at any vertex are distinct nonzero values summing to zero. For every edge e at v let c(v,e) be the flow value on either other edge incident at v. The coset of c(v,e) modulo the span of phi(e) does not depend on the choice. Oum uses vertex translations t_v with the condition

    t_u + t_v = c(u,e) + c(v,e) modulo span(phi(e)),   e=uv.

At a vertex the local labels associated with its three turns are the translation of its three edge-flow values: label t_v+phi(f) is the label on the turn between the other two edges. A global solution labels each edge with a consistent unordered pair of distinct labels. Each label has degree zero or two at a vertex, hence gives a union of circuits; the labels taken together cover every edge twice. In a loopless cubic graph no resulting circuit can occur twice: that would use both copies of its two edges at any of its vertices, leaving the third incident edge without a partner for either of its copies. Thus the construction also meets the original set-of-circuits convention.

At a boundary vertex v lying on S, write b_v for its sole H edge and s_v for either incident S edge. To prescribe label zero on S, force t_v = phi(b_v). If assigning label z_i to component S_i, force t_v = phi(b_v)+z_i instead. This guarantees that S_i is an entire circuit component of that label, rather than meeting any other edges locally. Every S-edge equation is automatic: take c(v,e)=phi(b_v) at both endpoints and the common z_i cancels. The remaining equations are on H with these fixed boundary translations.

Set d_e = c(u,e)+c(v,e). A dual assignment h on the H edges is admissible if h_e is orthogonal to phi(e) on every edge, and the xor of incident h values is zero at every vertex off S. There is no conservation constraint at the leaves on S, because those translations are fixed. By the same column-space/left-nullspace argument as in Oum §6, the affine equations are solvable exactly when the corrected right-hand side pairs to zero with every admissible h.

Here is an explicit local form of that test. At an interior cubic vertex choose notation p_i=phi(e_i) and h_i=h(e_i). From p_1+p_2+p_3=0, h_1+h_2+h_3=0 and h_i·p_i=0, all cross dot products h_i·p_j for i≠j equal a scalar lambda. The sum of the three h_e·c(v,e) equals lambda. If lambda=1 all three h_i are nonzero. If lambda=0 all h_i lie in the same one-dimensional perpendicular subspace and an even number is nonzero. In either case lambda is also the parity of the number of nonzero h there. Summing over interior vertices, internal-to-internal H edges cancel twice; what remains is the boundary sum of the nonzero indicators (an edge between two leaves would cancel twice as well). At a boundary vertex the remaining contribution is h(b_v)·(s_v+z_i).

It follows that the exact obstruction functional is

    Defect(h) = Σ over boundary leaves v of
                [h(b_v) ≠ 0] + h(b_v)·(phi(s_v)+z_i), over F2.

For z_i=0, the leaf term is one precisely when h(b_v) is the unique nonzero normal of the 2-dimensional plane spanned by the local flow values at v. The apparent nonzero indicator becomes linear on the admissible subspace, by the local calculation above. Thus it suffices to check a Gaussian basis. If the z_i are free variables, the dual additionally requires xor of boundary h over each prescribed component to be zero (the constraint from that label variable). exact.py implements two independent affine and dual tests, and verifies agreement on all fixture flows.

## Complete fixed-flow classification when H has rank two

Suppose the values on H span a plane P. Assume S nonempty and H connected. In the loopless simple case there is at least one interior vertex, so the remaining H graph after removing its leaves is connected. Every local flow plane at an interior vertex is P. Work in coordinates where P is the first two dimensions, transforming the h coordinates by the inverse transpose so dot pairings are unchanged. Write w for the third-direction unit vector in the flow space and n for its dual functional, and let B denote the nondegenerate alternating form on P. The coset bit beta_i of phi(e) modulo P is constant along each S component because the difference of successive S values is phi(b_v) in P.

For dual h, the local lambda at adjacent interior vertices is equal: the same H edge flow p is seen at each end, and the two choices of another vector of P outside its line differ by p, which h annihilates. Thus lambda is common across the interior. Every h on H can be written

    h_e = lambda * J(phi(e)) + k_e n,

where J(p) is the functional B(p,−) on P extended by zero on w, and k is a scalar binary flow conserved at interior vertices. Indeed both linear functionals on P annihilate phi(e) and have the same value lambda off its line. Conservation of J(phi) gives the claim about k. In particular xor of boundary k is zero.

If lambda=0, the zero-label defect is Σ k(b_v)(1+beta_i). When two components have different cosets, choose h=n on any H path between one leaf of each of those components, zero elsewhere. This gives defect one, showing necessity of identical cosets for a *common-label* prescription. If all beta_i are equal, the lambda-zero defect vanishes.

If lambda=1, all H h_e are nonzero, and the zero-label boundary sum is

    |boundary| + Σ B(phi(b_v), projection_P(phi(s_v))) + Σ k(b_v) beta_i.

The middle term on each S cycle is the sum of B(p_previous,p_next) for its projected S edge labels. Adjacent projected labels differ since phi(b_v)≠0. In F2², B of distinct projected values is one unless one of them is zero. Each zero contributes exactly two adjacent pairs of that second type; no adjacent pair contains two zeros. Thus the sum equals the cycle length modulo two. The first two terms cancel and if all beta_i are equal the last term also vanishes.

Therefore **the fixed-flow common-label lift exists if and only if all prescribed cycles' coset bits agree**. The same flow **always** lifts with prescribed component labels z_i=beta_i w: these exact fixed choices cancel the k·beta terms in both cases. All H pairs then lie in P (the boundary H-pairs do, and the third bit of t is constant across connected H away from leaves), and on an S cycle its other edge label is z_i+phi(e) in P. At most five labels occur overall, with each prescribed component labelled either zero or w. This is a fixed-flow classification and construction. The known existential 4/5-color consequences of contraction 4-flows are not new.

## Two exact method obstructions

- K3,3 with square 0–3–1–4–0. Number edges lexicographically (03,04,05,13,14,15,23,24,25). The fixed flow (4,2,6,3,1,2,7,3,4) is nowhere-zero with xor conserved (integer labels encode three bits). Any prescribed zero label forces t_0=6 and t_1=2. The 05 equation forces t_5 in {0,6}, while 15 forces t_5 in {5,7}. The two equations are incompatible. H is connected. Equivalently the scalar h=1 on path 0–5–1 gives odd boundary defect. All 1,092 nowhere-zero F2³ flows were checked: 420 permit the prescription and 672 do not. A different literal successful flow is checked in ordinary Lean, including label zero exactly on the square.
- The 8-vertex fixture in PATH-SCOUT.log has connected H and a genuine branching dual obstruction but **no** scalar path obstruction. The nonzero h values form a Y from interior vertex 2 to boundary vertices 6 (value 4 along 2–0–6), 4 (value 1 directly), and 7 (value 5 along 2–3–7). The xor 4+1+5 is zero in F2³ and the boundary defect is odd. For every scalar r, the Lean certificate gives a vertex subset closed under every H edge with r orthogonal to phi(e); its boundary membership is exactly the leaves whose normal is r. Therefore an eligible r-path cannot connect unlike boundary parities, even though the branching obstruction exists. This is a falsifier for relying on scalar path obstructions alone, not for the original conjecture.

## Replay

Standard Python 3.10+ and ordinary Lean 4.27.0 with matching Mathlib.

    sha256sum -c SHA256SUMS
    python3 exact.py
    python3 rank2_control.py
    python3 scout_path.py
    lean BoundaryFixture.lean
    lean BranchFixture.lean

The bounded certificates use ordinary decidable checking, no native_decide. The general fixed-flow criterion and rank-two proof are written above but not formalized end-to-end in Lean. No absolute priority claim is made.
