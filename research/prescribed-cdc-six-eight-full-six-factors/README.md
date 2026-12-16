# Eight full-six factors with a full-six seed

In a rooted trivalent tree with exactly six supported marks, suppose along a carried path eight off-path arms all support six marks and the carried branch before the lowest selected site does too. The senior attainable normalized profile is the complete affine stem coset. Arbitrary intervening forks may use any subset of the six marks. This is an exact sufficient condition, not an equivalence or a proof of the full six-mark conjecture.

## Six-mark low projection has at least eleven words

Use exact `(P,V)` child marginals with the update

    P' = V_X + V_Y
    V' = (P_X + V_Y) union (V_X + P_Y),

where addition means XOR sumset and V is the low word. See the preceding five-mark six-factor packet for derivation from the real fork and tau recodings. An alleged root with |V|≤10 forces every proper descendant to satisfy |P|,|V|≤10. Generate those states monotonically from single leaves, checking for six supported marks whenever |V|≤10, including cases with |P|>10. The packed bit generator is exact up to simultaneous S6 relabeling. It checks 521,205 orbit joins and produces 85 orbits, 15,271 labelled states with support sizes (6,30,340,5025,9870,0). A different direct point product implementation checks all 809,841 joins in a different representative order, verifying the listed orbit certificate and closure with no six-support low≤10 root. This establishes the lower bound. Literal rooted seed ((0,1),(2,(3,(4,5)))) attains equality, independently calculating its complete unprojected profile.

## A three-factor selection in dimension five

Given an affinely spanning D⊆F2^5 with |D|≥11, and a linearly spanning high set X, there is x∈X nonzero such that the image of D modulo ⟨x⟩ has at least seven elements.

* For |D|≥13, every quotient fiber has size at most two.
* For |D|=12, any bad x (quotient size≤6) pairs every point of D within D. If all x in X are bad, their translations preserve D, hence all translations preserve D, impossible.
* For |D|=11, each bad x has exactly five paired fibers and one unpaired element. If all x in X are bad, take three independent directions among them. Across those three directions the total edge boundary of D is exactly three. Their cosets partition the ambient space into 3-cubes. Each partially filled cube has at least three boundary edges, and equality occurs only with one or seven vertices: at sizes two and three there are at most one and two internal edges by triangle-freeness; at size four bipartiteness gives at most four; complement gives the other cases. Hence precisely one cube is partial, with one or seven vertices, forcing |D|≡1 or7 mod8, contrary to eleven.

Passing to the quotient by the chosen x preserves affine spanning and the linear spanning of the other high sets. Apply the previous dimension-four lemma to the projected D and any two other actual full-support high sets. The lemma produces two independent directions in the quotient whose two-span with D covers that quotient. Lifting high words from their actual factors gives three independent highs x,y,z upstairs with D+span(x,y,z)=F2^5.

## Eight-site exact palette and saturation

The preceding full-seed path construction applies unchanged. Ordinary Lean verifies all seven-bit interior gap patterns: use five off-arm high differences along output axis X, three along Y, and ensure final forbidden (the transported seed A axis) is not X. Thus the seed's Y-coordinate is v or p xor v, with full affine span and at least eleven values by the verified projection result. Choose a basis of high differences from the five X factors greedily, and three high differences from Y factors using the dimension-five lemma. In one fixed schedule the independent actual tau pairs cover a complete translate of X·E+Y·span(x,y,z). The actual seed visits every coset, saturating the affine profile. The independently composed palette permutations verify the same 128 patterns. As before a longer nonempty unary gap can realize all moves allowed for a singleton gap, and skipped arms can use any fixed valid state.

## Improved common-core bound

In a robust six-mark noflow every full-support branch profile lacks a pure pair period, by the verified through-five merge argument. A path of eight branch sites in the reduced common label-Steiner core would yield eight full-six factors, with a full-six seed before them, violating this condition. The reduced tree therefore has diameter at most eight (the interior vertices of a leaf-to-leaf path are its branch sites). A radius-four center yields at most 22 branch vertices (at distances zero to three), 24 leaves and 45 edges: there are at most 3·2^(d−1) vertices at each positive distance d≤4, and in the reduced tree every nonleaf has degree three. The at-most 1,190 unary vertices on each original corridor from the exact pumping result give no more than 46+45·1,190=53,596 core vertices. With the earlier exact cap-aware proper-arm bound, a robust six-mark noflow, if one exists, has a witness on at most

    (46 + 45*1190 + 2) * 21295 * 26 - 2 = 29,675,604,658 < 2^35

vertices. The conditional bound does not decide the six-mark problem. The descendant replacements are exact for full profiles and all 31 paired cuts as in the preceding packets, not just sufficient compatibility shortcuts for some cap.

## A sharp limitation of this marginal argument

Eleven points, affine spanning, and spanning high sets alone do not make a hypothetical seven-factor 5+2 version work. In F2^5 in bit notation, take D={0,1,2,4,5,6,8,9,10,15,16} and both high sets X=16+(D\{16}). All three sets satisfy the required span assumptions. For every two distinct high choices from X, the union D+span(x,y) contains exactly 28 of the 32 points, never all. The literal check exhausts all 45 choices. This example only refutes a marginal-only argument under these relaxed assumptions: no actual rooted realizing profiles or noflow witness are claimed, and other schedules can use more of the two-coordinate seed correlation.

## Replay

Run `./replay.sh` with C++20, Python 3, and Lean 4.27. It regenerates the projector certificate and checks its completeness independently, verifies the explicit minimum witness, the small cube law, and all palette patterns, and uses ordinary Lean reduction and induction for the palette and numerical statements. The graph argument and dimension-five reduction are given as written proofs above. No external data, binaries, solver, or network is required.
