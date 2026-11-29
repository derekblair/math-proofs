# Odd-modulus obstruction for three-terminal graph gadgets

**Scope.** A restriction on one proposed vertex-replacement construction for Erdős–Gyárfás, not a proof of the conjecture or a priority claim. The algebra is Lean-checked; the elementary graph-to-algebra reduction below is not formalized.

## Claim

Let (H) be a finite simple 2-connected graph, and let (T) consist of at least three vertices of degree two. Let (m>1) be odd. Suppose that for each distinct (s,t\in T), all simple (s\)–(t) paths have the same length residue modulo (m) (the residue is allowed to depend on the pair). Then all these residues are zero.

Fix terminals (s,t) and choose a third terminal (u). In a 2-connected graph there is a cycle (C) through (s,t).

* If (u\in C), let (a,b,c) be the successive arc lengths modulo (m). The two paths in (C) for each pair give (a=b+c), (b=a+c), (c=a+b). Apply `three_arcs`.
* Otherwise the 2-fan form of Menger's theorem supplies an ear containing (u), with distinct endpoints (p,q\in C) and no other intersections with (C). The endpoints cannot be (s,t), since an endpoint has at least three neighbors in the union. The union is a theta with branches between (p,q).
  * If (s,t) lie on one branch, label its consecutive pieces (p,s,t,q) by (a,b,c); the other cycle branch by (d); and the ear pieces (p,u,q) by (e,f). For (s,t), compare the direct piece with both paths using the other branches; for (s,u), compare the direct route via (p) with the routes via (q) and via (p,q) using branch (d); for (t,u), compare the direct route via (q) with those via (p) and (q,p) using (d). These are exactly the six equations in `theta_same_arc`.
  * If (s,t) lie on distinct branches, label (p,s,q) by (a,b), (p,t,q) by (c,d), and (p,u,q) by (e,f). For (s,t), use the paths through (p) alone, (q) alone, and through both using the ear in either direction. For (s,u), compare the paths via (p) alone, (q) alone, and (p,q) using the branch through (t). For (t,u), compare (p) alone with (p,q) using the branch through (s). This gives the equations in `theta_distinct_arcs`.

Since 2 is invertible modulo odd (m), each displayed instance satisfies the injectivity hypothesis. A simple (s)–(t) path using only the displayed arcs therefore has residue zero. The assumed equality of residues gives the claim for all paths, and (s,t) were arbitrary.

## Vertex-replacement consequence

Replace every vertex of a finite simple base graph of minimum degree at least three by a disjoint gadget as above, one degree-two terminal per incident edge, and each base edge by a single inter-gadget edge. Assume each pair in every gadget has fixed path residue. Every simple base cycle lifts to a simple cycle of the same residue: select one simple terminal-to-terminal path in each gadget on that base cycle. So this construction cannot make every lifted simple cycle divisible by (m).

Indeed, a longest simple base path (v_0,\ldots,v_k) has all neighbors of (v_k) on that path. If (v_i) is its earliest neighbor, the path segment from (v_i) to (v_k) plus edge (v_kv_i) is a cycle. Since (v_k) has a third neighbor besides (v_i) and (v_{k-1}), there is a chord from (v_k) to another vertex of the cycle. The chord and the two arcs form a theta with one branch of length exactly one. The three simple cycle lengths cannot all vanish modulo (m), by `three_arcs` (or simply by adding the two sums containing the chord and subtracting the third).

This does not rule out constructions with multiple path residues, non-2-connected gadgets, longer connectors, or strategies avoiding dyadic residues without putting all cycles in the zero class.

## Replay

Use Lean 4.27 with matching mathlib. Run `lake env lean TerminalResidues.lean` from an initialized mathlib project, using the path to this source file if elsewhere. The three printed axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.
