# Contextual Hamilton parity at six and eight cubic ports

2026-12-03. Every cubic gadget with six or eight distinct terminal vertices of internal degree two has the same Hamilton-cycle parity, under **every** external attachment, as an F₂ linear combination of small trivalent trees. The trees have four or six vertices, respectively. It suffices to use at most 14 trees for six ports or 84 trees for eight. The external side need not be cubic if the question is parity of Hamilton cycles in the joined graph; it may also prescribe the use of an external edge or any other exterior state. This is not a statement about the parity of an internally marked gadget, raw integer counts, existence, or unrestricted Sheehan.

## Boundary data

A boundary state is a nonempty even set U of selected labelled ports and a perfect matching P of U. The gadget signature s[U,P] in F₂ counts spanning vertex-disjoint path covers with these ends and pairing P. Allow a zero-length path at a vertex carrying two selected ports in a tree template: when it is glued, its two external incidences give that vertex degree two. A Hamilton cycle in a graph with at least one vertex on each side has exactly these path-cover data on either side; a closed component on one side cannot belong to it.

Let J be the block-diagonal matching connectivity matrix. Its block for U has entry one at P,Q exactly if their multiset union is a single cycle, including doubled edges for |U|=2. For arbitrary exterior path-cover data t, the joined parity is sᵀJt. This remains true with arbitrary exterior marks (just restrict the counts forming t). Thus it suffices to prove equality of J s, not equality of all raw signature coordinates. This pairing is the standard [matching connectivity matrix of Cygan, Kratsch and Nederlof](https://arxiv.org/abs/1211.1506), applied at each boundary support, not only at full support.

## All original gadgets satisfy cap equations

For each perfect matching M on the full port set, attach separate labelled cap edges for its pairs. This makes the original gadget cubic. Fix one cap edge e in M. By [Smith–Thomason parity](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), an even number of its Hamilton cycles use e, also allowing parallel edges distinguished by label. Cutting the used cap edges back open gives the equation
```
sum s[U,P] = 0 over all U,P with U a union of pairs of M,
e included in those pairs, and P joined to M|U forming one cycle.
```
In particular the actual signatures lie in the kernel K of this completely explicit closure matrix. This is the all-port extension of the four-port argument in [CUBIC-FOUR-PORT-PARITY-BASIS.md](CUBIC-FOUR-PORT-PARITY-BASIS.md). No assertion that every vector of K is a raw realizable signature is needed.

## Exact finite rank certificate

The replay constructs every set U and every matching P by recursively pairing the least unpaired port. For each full M and each e∈M it constructs the above row from the literal connectivity of alternating matchings, and eliminates over F₂. It builds a basis of the full kernel K by assigning each free coordinate in turn and back-substituting. It independently constructs the connectivity blocks using component unions, and applies J to every kernel basis vector. For tree witnesses, it directly selects tree edges and port incidences so that every tree vertex has degree two and records the induced pairing of ends. Each tree signature is checked against every independent cap row, and its image J s is checked to lie in J K.

| ports | raw coordinates | rank of cap equations | dim K | rank J | dim J K | independent tree images |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 75 | 35 | 40 | 49 | 14 | 14 |
| 8 | 763 | 204 | 559 | 288 | 84 | 84 |

For six ports the seeded list reaches the full image in 25 labelled trees. For eight it takes 109. The seed only chooses the order of explicit tree templates; it is not used to certify a probabilistic rank, since all elimination and containment are exact and the replay emits the independent labelled tree witnesses. Equality follows because the tree image span is contained in J K and has the same dimension. Consequently for any original gadget, its J s can be expanded in the displayed basis, and replacing a gadget with that linear combination changes no exterior Hamilton parity. The rule applies one gadget at a time in any network with a nonempty exterior at each replacement.

This advances the structural reduction, not the global Hamilton-existence step. It says that at six and eight ports, raising local gadget complexity alone cannot add a Hamilton-parity signal to an exterior calculation. It does not settle what parity constructions with correlated or internally marked gadgets can do. In particular it does not imply all high-connectivity quartics admit a simple rooted reduction.

Run `node check-six-eight-port-contextual-basis.js`; the full quantified graph argument is written, and the finite ranks are replayed exactly. Not Lean-formalized and no novelty claim.
