# Every local cubic four-port gadget has split-vertex parity

This is an exact limitation of a natural route to the full quartic problem: replace each 4-valent vertex by a cubic four-port gadget, then use the parity of Hamilton cycles through a marked **external edge**. Arbitrarily large local gadgets give no new boundary signatures modulo two beyond linear combinations of the three ways to split one vertex into two.

## Boundary signature

Label four distinct terminal vertices 1,2,3,4. Terminals have degree two inside the gadget; every other vertex has degree three. Let (h_{ab}) count spanning paths with endpoints (a,b). Let (t_{ab|cd}) count spanning covers by two disjoint paths with ends paired (ab|cd). These are all local ways a global Hamilton cycle can visit the gadget, provided the cycle must visit another gadget too. A selected port is used by an external edge. Local paths cover all internal vertices, and no closed local component is allowed.

Cap the gadget with labeled edges (ab) and (cd). A Hamilton cycle through the (ab) cap either does not use (cd), in which case opening the cap gives an (ab)-path, or uses both, in which case both caps are opened to leave a cover of one of the two cross pairings. The pairing (ab|cd) instead makes two closed components. [Thomason's cubic edge parity](https://doi.org/10.1016/S0167-5060(08)70511-9) now gives, modulo two,
```text
h_ab = h_cd = t_ac|bd + t_ad|bc.
```
The same proof works when a cap is parallel to an existing edge: keep edges individually labeled. In the path-rotation proof, a parallel edge to the last used edge induces a reversible move swapping the last edge, while closing edges to the first vertex count the same distinct cycles as before. The handshake parity remains unchanged.

The three equations, one per complementary pair, imply that the sum of the three (h)'s incident to any fixed port is zero modulo two. An odd path count between the two red ports forces an odd path count between the two blue ports, as well as an odd total of cross-paired four-port covers. In particular, a gadget cannot have a unique red/red spanning path, forbid blue/blue paths, and realize exactly the desired red-preserving Hamilton states. Nor can all six 2-port connections each have exactly one path even if four-port states are allowed.

## Exact quotient for an entire cubic replacement

The elementary gadget for a pairing (P) is an edge between two vertices, one vertex carrying each paired pair of halfedges. Its four-port signature is exactly the unit basis vector (t_P=1). Its spanning path uses the internal edge and joins two ports on opposite ends, so its (h)-part is the corresponding cross-pair indicator. In this simple representation two ports may share a vertex; the singleton at that vertex is an allowed path component in a 4-port state because each selected port adds one external incidence.

It follows that the full 9-coordinate parity signature of an arbitrary cubic gadget is the sum of the three elementary signatures with coefficients (t_P). This also exhausts all three-bit choices with distinct terminals: the replay exhibits eight simple gadgets, one for each choice.

For a network of gadgets, expand the number of global Hamilton cycles through the marked external edge by the selected external edges and local boundary states. Only selections whose paired terminal strands form one global cycle contribute; their multiplicity is the product of local counts. Thus modulo two the expression is multilinear. Substitute the elementary decomposition at every vertex and expand: each term is a graph in which every vertex has merely been split across one of the three pair partitions. Consequently **neither increasing gadget size nor mixing arbitrary local gadgets yields an additional external-edge Hamilton parity constraint** beyond the elementary splits. This does not exclude integer counts, internally marked gadgets, or nonlocal/correlated reductions. It is an exact barrier to this parity-only argument, not a counterexample to Sheehan.

Run `node research/reports/2026-11-29-sheehan-three-cut/replay-cubic-four-port-basis.mjs`. It recomputes all nine state counts independently on eight distinct-terminal, simple labeled examples. Additional exact checks sampled 1,000 cubic four-port graphs at orders 4, 6, 8 and 10. The universal graph argument is written here and is not yet formalized in Lean. No priority claim.
