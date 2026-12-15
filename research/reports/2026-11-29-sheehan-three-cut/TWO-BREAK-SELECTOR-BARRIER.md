# Shared red connectors, two blue phases, and failure of the two-break choice

Let the simple 4-regular graph consist of a red Hamilton cycle and a blue 2-factor. For any fixed set R of retained red edges, the missing-blue bits on each blue cycle C=(v_0,...,v_{m−1}) satisfy
```text
 b_(i−1)+b_i = d_R(v_i).
```
Indeed each vertex loses as many of its two blue edges as it gains red edges. Values 0 or 2 fix their two neighboring bits alike; a degree-one vertex flips the bit. With any fixed marker, all subsequent missing bits are uniquely determined. Compatibility means every run of degree-one vertices between successive markers has odd length exactly when their marker types differ. If there are no markers, the cycle must be even and has the two alternating choices. This solves the local degree equations exactly, without assuming connectivity.

## The one-red-per-even-vertex sector

In the separated family the red cycle alternates between O and E; the blue factor consists of two odd cycles on O, one even cycle on E. Choose one red neighbor (left or right in cyclic order) for each E vertex. Direction changes are exactly the degree-0 and degree-2 markers on O, and degree-one holds at all other O vertices. In particular choose a half-open arc of E vertices with right orientation, all others left, with exactly two changes at any prescribed pair of markers in distinct O cycles. The marker entering the right orientation has red degree zero; the other has degree two. Both odd cycles admit unique blue completions since each has one fixed marker and an even-length run of flips. The E cycle has the two perfect matching phases. Thus every separated input has this family of spanning two-factors, but it does not always have a Hamilton cycle among them.

In terms of switches, delete the missing blue edges, retain the prescribed red choices, and demand connectivity as well as every vertex having degree two. For finite certification it suffices to enumerate the two ordered markers and both parity phases; there are 4|O₁||O₂| possibilities with markers distinct and on different cycles. Two changes on the same O cycle leave the other odd cycle with all degree-one marks, which is infeasible, so the enumeration covers every feasible two-change choice.

## Infinite failure, with explicit protected alternates

Take n=4m with m odd ≥5. Red edges are consecutive numeric vertices modulo n. The odd blue cycles are A_j=4j and B_j=4j+2 in increasing j order (modulo m), and the even blue cycle is E_j=2j+1 in increasing j order (modulo 2m). This is simple, quartic and separated. Every feasible two-change selector gives disconnected two-factors in **both** E phases.

In the phase for which the degree-two marker lies between the E vertices of a single matching edge, it has red edges to both of those vertices and no retained blue incident edge. This is an isolated triangle.

In the other phase, rotate numeric vertex indices (a shift by two exchanges the names A,B) so that the degree-zero marker is B₀ and the degree-two marker is A_b with 1≤b≤m, where A_m=A₀. The E matching edges are E_(2j)–E_(2j+1), hence group around B_j. Contract these disjoint E-path matching edges along their two selected red attachments to form links on O. The links are:
- A₀–A₁ for j=0 (both E neighbors avoid B₀).
- B_j–A_(j+1) when 1≤j<b (both choices right).
- B_j–A_j when b≤j<m (both choices left).

The retained B-blue paths are B_(m−1)–B₀–B₁ and the adjacent pairs B₂–B₃, B₄–B₅, …, B_(m−3)–B_(m−2). The retained A-blue edges match consecutive pairs starting A_(b+1)–A_(b+2) around the odd cycle and skip A_b. There is always a proper isolated component:
- b even: A₀–A₁ is an A matching edge, parallel to the special link. Expanding that link gives an isolated four-cycle.
- b odd with 3≤b≤m−2: B_(b−1)–B_b is one of the ordinary B pairs, and both endpoints link to A_b. The expanded component is isolated.
- b=1: B₂–B₃ links to A₂–A₃, which is a retained matching edge. b=m: B₂–B₃ links to A₃–A₄, also retained. In either case those matching pairs and links close a proper component.
In these cases every vertex of the indicated cycle already has degree two within it, and its size is bounded by eight, less than n.

The same graphs have an explicit protected four-red Hamilton cycle: start at 0, take the wrap red edge to n−1, traverse the decreasing odd indices down to 5 by blue edges, use red 5→6, traverse B increasingly from B₁=6 around to B₀=2, use red 2→1, blue 1→3, red 3→4, then traverse A increasingly from A₁=4 around to A₀=0. This uses every vertex once and keeps the wrap edge. Thus the obstruction is exactly about the two-break one-red-per-E selector, not Sheehan, and not even about the absence of short alternate switches.

The literal replay enumerates both phases, reconstructs the local blue bits and checks connected components independently. It includes the n=20 case (all 100 ordered marker/phase outcomes disconnected), the explicit protected alternate, and 17 family sizes from m=5 through 37, verifying 36,516 marker/phase outcomes. Lean checks every degree-two/no-connectivity claim in the 100 finite outcomes and the explicit 20-vertex four-red protected witness. The general argument above is written mathematics, not a uniform Lean theorem. No priority claim.
