# Projective polyhedral cubic maps with face lengths 5 through 9

**Theorem.** Every finite connected simple cubic graph polyhedrally cellularly embedded in the real projective plane, whose facial lengths are between five and nine, contains a simple cycle of length 4, 8, 16 or 32. There is no ordinary-girth, cyclic-connectivity or width assumption. This extends the [length-five-through-seven case](../erdos-gyarfas-projective-innermost-triangle/PROOF.md). The bound neither settles arbitrary projective cubic maps nor proves the full Erdős–Gyárfás conjecture.

Suppose there is no C8, C16 or C32. In particular there is no 8-face, so the lengths are in {5,6,7,9}. The [literal clean-wheel census](../erdos-gyarfas-clean-nine-wheel/PROOF.md) applies: ordinary girth was not used in its embedded-wheel construction, only simplicity of the facial cycles, their lengths at least five, and the polyhedral cubic corner overlaps.

Write D_k for the number of degree-k dirty dual vertices, those incident with a nonfacial dual triangle, and D for their total. By the [innermost disk argument](../erdos-gyarfas-projective-innermost-triangle/PROOF.md), all these nonfacial triangles are essential. Indeed a minimal contractible nonfacial triangle would have clean interior vertices, where the list rules out clean pentagons with all required dirty neighbors on the three boundary vertices. The triangular disk curvature then contradicts all interior degrees at least six. Neither step requires ordinary girth.

## A bound from every dirty vertex

If D=0, there can be no pentagon: type 66666 needs dirty hexagonal neighbors and the other two types need dirty heptagonal and enneagonal neighbors. Euler gives P−L−3N9=6 for the face counts, so P=0 is impossible. Thus D≥3.

For ANY essential dual triangle Q, every other essential triangle meets it because any two essential circles in the projective plane intersect. All dirty vertices are therefore in Q or adjacent to Q. Use the same six-slot discount as in the [essential-triangle proof](../erdos-gyarfas-projective-essential-triangles/PROOF.md), Section 2: the two face incidences on each of its three edges give six outside occurrences; each outside vertex adjacent to j triangle vertices supplies at most j−1 of these occurrences, since all three would cap Q by a disk. This gives

    D ≤ sum_{v in Q} d(v) − 9.

In particular D≤18. A dirty vertex of degree k is in some Q, so if there is no dirty nine, D≤k+2·7−9; otherwise D≤k+2·9−9. For k<9, moreover, Q must use at least one degree-nine neighbor when D>k+5 (two others of degree at most seven cannot suffice), and at least two when D>k+7 (one nine and one at most seven cannot suffice). Let f(D,k) be 2 in the second case, 1 in the remaining first case, and otherwise 0. Counting distinct edges from the degree-5/6/7 dirty vertices to degree-nine dirty vertices yields

    f(D,5) D5 + f(D,6) D6 + f(D,7) D7 ≤ 9 D9.

This counts each needed edge only once from its non-nine endpoint; it makes no assumption about distinct endpoints on the nine side.

## Reserve dirty-neighbor capacity

Every dirty vertex has at least two distinct dirty neighbors, namely the others in some essential triangle. Count A clean pentagons of type 66666, B the other two clean pentagon types, H clean hexagons, L clean heptagons, and M clean enneagons. The clean-neighbor capacities of a dirty 6, 7 or 9 are at most 4, 5 or 7 respectively. Therefore the same local wheel words as before imply

    5 A ≤ 4 D6;
    2 B ≤ 5 D7;
    2 B ≤ 7 D9;
    2 B + 2 H ≤ 7 D9 + 9 M.

The last count combines distinct incidences of enneagons with B-pentagons and with clean hexagons. B-pentagons may only use dirty enneagons; clean hexagons may also use clean ones.

Euler's equation at characteristic 1 and cubicity give

    D5 + A + B = D7 + L + 3(D9+M) + 6,
    n + 2 = 2(D + A + B + H + L + M).

The integer constraints imply n≤40. The separate Python enumeration ranges over all dirty counts under the explicit dirty bound, then the complete A,B ranges, determines L once M is chosen, and selects maximum admissible H since the order increases in H. This even permits a relaxed maximizing row with D5=D7=D9=0, D6=11, A=8, B=H=M=0 and L=2; no such map is asserted. The signed-free Lean budget proves the same implication by finitely splitting D and applying integer arithmetic.

Finally [Theorem 5.1(3), Towards a more structured search for Erdős–Gyárfás counter-examples](https://arxiv.org/abs/2609.28594) proves the conjecture for every cubic graph up to 48 vertices. At n≤40 this supplies one of lengths 4, 8, 16, 32. In the residual the last three were excluded, giving C4. In particular if ordinary girth is at least five, the embedded map must have C8, C16 or C32.

The new local arithmetic is kernel-checked in Lean 4.27. The graph/topology proof and the cited small cubic result are separate; the external exhaustive search is not replayed or Lean-formalized here. No priority claim. Run sh replay.sh with Python and the pinned Lean toolchain.
