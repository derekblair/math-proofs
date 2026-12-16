# A permutation-cycle criterion for invariant brick switches

This is a folded matched-rail result. It gives an exact test for a structured mask and produces an unbounded family with both index parities moving. It is not the unrestricted folded-rail statement or Sheehan's conjecture.

Let rails A,B each run from outer to inner, with rungs A_i B_{p(i)}. The permutation p preserves index parity. Use aligned consecutive bricks (2j−1, 2j), and choose a nonempty set U of t bricks whose odd index set is carried to itself by p and whose even index set is also carried to itself. This includes choosing all bricks at even rail length. If the rail length is odd, the unpaired final index is simply excluded. On the selected bricks write α,β for the induced permutations of the ordered odd and even labels, respectively, each numbered 1,…,t.

Select both rungs of every chosen brick. Because U is invariant under each parity, the selected rung endpoints on each rail are exactly the chosen bricks; delete each chosen brick's interior rail edge on both sides. The deleted edges match all and only the selected endpoints. Even for adjacent selected bricks, these are also the uniquely forced deletions. Contract each retained red segment to a block, indexed 0,…,t from outer to inner on each rail. The even endpoint of selected brick j is in block j, and its odd endpoint is in block j−1. Edges are kept distinct when contraction yields parallel edges. Add virtual cap edges A_0B_0 and A_tB_t.

The capped contracted graph is the union of two perfect matchings. Name their A-to-B maps O and E. Their complete definitions are
```text
O(j−1) = α(j)−1    for 1≤j≤t;   O(t)=t   (inner cap)
E(j)   = β(j)      for 1≤j≤t;   E(0)=0   (outer cap).
```
Their components correspond exactly to cycles of Ψ=E⁻¹∘O on {0,…,t}: traverse one O edge then reverse one E edge. Thus the mask gives a usable outer-to-inner cover **if and only if Ψ is a single (t+1)-cycle**. Indeed a usable two-cover joins into a single capped cycle, and conversely deleting both caps from a single cycle yields two paths with one endpoint in each cap. Contraction neither loses a component nor conceals a cycle because retained rail blocks are paths with their own attachment ports.

Whenever it works, this mask preserves the original terminal pairing even in the folded graph. Starting at A_0 after removing the caps, the first edge comes from O. Along the resulting alternating traversal one cannot meet B_t along an O edge before reaching A_t, as O(t)=t. The first inner end met is therefore A_t. The other path joins B_0 to B_t. All selected rungs make it different from the all-rail reference.

A necessary sign check is `sgn(α)sgn(β)=(-1)^t`; a (t+1)-cycle has this sign, and adding the fixed end to either permutation leaves sign unchanged. Sign is not sufficient: the exact criterion is the stated composition.

## An unbounded constructive family

Fix t≥2 and **any** α moving its first brick. Then the O-cycle containing 0 has a representative other than 0. Every other O-cycle also has a representative in {1,…,t}; the O-cycle containing t is the singleton {t}. Choose one such representative from each O-cycle. Let E act as a single cycle on those representatives in any cyclic order, fixing everything else; it is supported on {1,…,t}, so gives a legitimate β. Now Ψ is one cycle. To see this, in each O-cycle cut the edge leading into its chosen representative. This makes one directed path through that cycle, from its representative to its predecessor (a singleton is a zero-edge path). The composition E⁻¹∘O reconnects each predecessor to the representative of the preceding chosen cycle in the cyclic order of E. The directed paths are joined into one spanning directed cycle.

In particular, if α is any t-cycle and β swaps t with any j∈{1,…,t−1}, the two O-cycles are joined and the cover is usable. The general family covers all t!−(t−1)! choices of α moving its first brick, each with at least one nonidentity β, for every t. The same construction applies within a selected invariant U, without requiring the rest of p to be fixed. For an odd reflection-symmetric original problem these usable folded covers lift to alternate same-pairing covers, as in the neighboring lifting lemma.

## Exact one-sided counts

Fix α, hence O. Let u=O⁻¹(0). Valid E are precisely permutations fixing 0; a proposed full cycle Ψ determines E=O∘Ψ⁻¹. Thus E fixes 0 exactly when Ψ(u)=0. If u=0 (equivalently α fixes its first brick), no full cycle has that prescribed fixed point. Otherwise contracting the directed arc u→0 gives a bijection with cycles on the t remaining objects. Exactly (t−1)! choices of β succeed. Dually fixed β has (t−1)! successful choices of α precisely when β moves its last brick: the required arc is t→E⁻¹(t). For independent uniform α,β, the success fraction is (t−1)/t²; conditional on α moving its first brick it is 1/t.

Within the representative family, the cycles of E⁻¹O equal the cycles of E on chosen representatives plus the unrepresented cycles of O. This follows by cutting the original represented cycles at their representatives as above, then reconnecting according to E's actual cycle decomposition. If c is the number of O-cycles and every one is representable, the single-cycle representative subfamily has size (c−1)! times the product over O-cycles of their numbers of eligible nonzero representatives.

## A structured limitation

If α=β is the same cyclic rotation by s on t ordered bricks (0<s<t), the composition is exactly the 3-cycle (0, t, t−s), with all other points fixed. In particular a common cyclic rotation of order at least three has no usable invariant-brick mask: every nonempty invariant subset has at least three bricks, and its two induced permutations are again the same nontrivial cyclic rotation in the selected order. This is only a restriction on this method. At the rotation's wrap, two increasing adjacent image bricks appear in inverted order; the four-rung switch in the neighboring folded-switch report supplies an alternate with a mask that need not be invariant.

The replay tests literal selected-edge components against Ψ, including arbitrary gaps between chosen bricks, and verifies the representative-splice construction. The Lean file checks the alternating step and an exact finite both-parities-moving witness, not the graph theorem end to end. No unrestricted claim, no priority claim.

Classical matching-cycle background: [Fink, Matching graphs of hypercubes and complete bipartite graphs](https://kam.mff.cuni.cz/~fink/publications/eurocomb07.pdf).