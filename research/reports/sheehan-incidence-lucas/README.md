# A disconnected incidence lift creates a Lucas number of Hamilton cycles

The previous fixed-orientation construction kept every alternating incidence cycle connected in the lift. That assumption matters: an adversarial interactive Neon XHigh pass suggested the modulus-two counterexample below. Its extension has an exact description for **every** modulus m≥2: the lifted directed graph has exactly L_m directed Hamilton edge sets, where L_m is the Lucas number (L_0=2, L_1=1); its base has exactly one. This is about a fixed Eulerian orientation, not a disproof of Sheehan's conjecture.

Use the simple quartic graph with vertices Z/9Z and edge jumps ±1 and ±3. Orient h:v→v+1 and f:v→v+3. The first is Hamiltonian and the second has three triangles. The bipartite incidence graph has one component, because alternating h and inverse f gives v→v−2. Thus its only two directed 2-factors are h and f, and only h is Hamiltonian.

Lift over Z/mZ with voltage +1 on h-arc 8→0 and f-arc 7→1, and zero on every other forward arc. The h-lift is one Hamilton cycle. The alternating permutation sends (v,t) to (v−2, t+[v=8]−[v=0]); the base orbit has net zero and splits into m orbits in the lift. Each orbit is specified by the residue label

    s = t + [v ∈ {1,3,5,7,8}].

The label is invariant under the alternating permutation and every orbit visits all nine v-values, so this labels each alternating component exactly once. Choose the f-edges on a subset X of these components, and the h-edges on the others. These are all directed spanning 2-factors, because each bipartite incidence component is a single even cycle.

* If s and s+1 both lie in X, the three vertices (0,s), (3,s), (6,s) form a directed f-triangle in the chosen factor. Their labels are s,s+1,s respectively. The selected factor is not Hamiltonian.
* If X contains no adjacent labels modulo m, each selected label s affects a disjoint interval of the h-cycle: the two full raw layers s−1 and s. For this selected label, all changed tails and heads lie in the interval. The outgoing h-edge from (8,s) remains unchanged, because that tail has label s+1. In the normalized interval consisting of raw layers 0 and 1, a single selected label 1 gives the directed path
  `(0,0),(1,0),(4,0),(5,0),(8,0),(2,0),(3,0),(6,0),(7,0),(1,1),(2,1),(5,1),(6,1),(0,1),(3,1),(4,1),(7,1),(8,1)`,
  exiting to (0,2) on h. It visits all eighteen vertices. Translating each disjoint interval and preserving the original connecting edges leaves one Hamilton cycle. The same argument works at m=2, where a single selected label covers both raw layers and the final edge wraps to the first.

Therefore the Hamilton choices are exactly the independent subsets of the cyclic label set: for m≥3 there are F_(m+1) choices avoiding label zero and F_(m−1) choosing it, with the usual Fibonacci F_0=0,F_1=1. This gives L_m, and m=2 gives three explicitly. Distinct subsets choose different directed arc sets; the orientation has only one direction for each undirected edge, so they give distinct edge sets as well.

`lean IncidenceLucas.lean` checks the adjacent-label triangle symbolically over integer layers and checks the eighteen-vertex local path and its coverage. The path checks have no axioms; the triangle proof uses only `propext` and `Quot.sound` in Lean 4.34.1. `node replay.js` checks all 131,068 choices through m=16, comparing the literal successor permutation with the no-adjacent-label test, plus single-switch checks at m=17,23,51,101. The modular gluing and all-m Lucas formula are written arguments. No priority claim.
