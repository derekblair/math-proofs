# A high-girth obstruction for the open-neighborhood formulation

For arbitrarily large girth there are simple quartic graphs that are a union
of two spanning cycles and admit no set independent in a displayed red
Hamilton cycle and **totally dominating** in the complementary blue
2-factor. Here total domination requires an actual blue neighbor in the
set at every vertex, including the vertices in the set.

[Haxell, Seamone and Verstraëte (2007)](https://mathweb.ucsd.edu/~jverstra/independent-final.pdf)
use the actual-neighbor definition in the introduction and §2.1 and state
a high-girth question as Problem 2. Their high-girth argument in §2.4
instead counts the vertex itself. [Goedgebeur et al., Question 3](https://arxiv.org/html/2211.08105#S4)
use the closed convention. The result here only refutes the open-neighborhood
formulation. It does not resolve the closed-neighborhood question or Sheehan's
conjecture. In fact our explicit graph has a closed-neighborhood witness.

## What open neighborhoods force

Orient the red spanning cycle. Rotating an independent set S one step gives
a disjoint copy, so 2|S|≤n. Orient all complementary cycles. Their forward
and backward images of S must together cover the vertex set, so n≤2|S|.
Consequently 2|S|=n, red membership alternates, and the two blue images
are disjoint. Thus every vertex has exactly one blue neighbor in S.

On a blue cycle whose binary membership word is x, this says
x(i+2)=1−x(i). Each component length is divisible by four: the word repeats
in groups of four with opposite bits at distance two. Conversely if n is
even and the red parity word has this rule on every blue component, either
red parity class is a totally dominating set. In particular:
- If n is not divisible by four, open-neighborhood domination is impossible
  for **every** choice of Hamilton cycle in any simple quartic graph.
- If n is divisible by four, a blue path of length two with endpoints of the
  same red parity prevents total domination for that displayed red cycle.
  This is more than an order-parity obstruction.

The standard cycle total-domination distinction at order 2 mod 4 is
also recorded by [Henning and Yeo](https://doi.org/10.1007/s00373-011-1033-2).
The short incidence argument here explains why both colors must
simultaneously reach their extremal cardinalities.

## Preserving Hamilton cycles while increasing girth

Fix minimum girth g≥3 and a red Hamilton cycle on sufficiently many
vertices. Vary a blue Hamilton cycle on the same vertices; temporarily
allow a red edge and a blue edge to be parallel and count this as a
two-edge cycle. Optionally require a small protected set of blue edges,
provided it extends to a blue Hamilton cycle and its union with red
has no cycles shorter than g.

Put B=1+4(1+3+...+3^(g−2)), a bound on the size of a radius-(g−1)
ball in degree at most four. Take n>4B plus the number of protected
blue edges. At a configuration minimizing lexicographically the numbers
of cycles of lengths 2 through g−1, suppose a shortest bad cycle has
length ℓ. It uses an unprotected blue edge ab. At most 4B blue edges
meet the two radius-(ℓ−1) balls around a,b. Choose an unprotected
blue edge cd outside those balls. In the cyclic blue order a,b,...,c,d,...,
replace ab and cd by ac and bd. This reverses one segment, preserves a
blue Hamilton cycle and leaves all protected edges intact.

In the old graph after deleting ab and cd, cross paths between the two
endpoint pairs have length at least ℓ. Any old path within either pair
has length at least ℓ−1, since its removed edge would have closed a
shorter cycle. A new cycle using one inserted edge needs a cross path.
With both inserted edges it needs at least one cross path, or two
within-pair paths. Its length in either case is bigger than ℓ. This
contradicts minimality, since the selected ℓ-cycle was destroyed and
no equally short cycle was created. The absence of a two-edge cycle
makes the union simple. The proof also gives a deterministic descent:
repeatedly eliminate any shortest bad cycle. The shortest length
never drops, and at a given length each step strictly reduces its
current count.

For the first conclusion choose n odd, or n≡2 mod 4. For examples of
order divisible by four, protect the blue path 0,2g,4g in the red
cyclic vertex order, with n sufficiently large. The three vertices
have the same red parity and pairwise cyclic red distance at least g.
The initial red plus protected path has no bad cycle. The switch result
preserves the path, and the endpoint parity obstruction applies.

## Exact checks

[TotalDomination.lean](TotalDomination.lean) checks the finite-set cardinal
argument, the exact-one blue condition, divisibility of a component by
four, and the arithmetic of the two-new-edge switch. The graph-level
switching and its termination proof are written, not end-to-end formalized.

[The order-171 graph](order171.json) is simple, has no cycles of length
2 through 5, and has 72 cycles of length 6. Its listed 69-vertex set is
independent in red and dominates the blue **closed** neighborhoods.
The complement is a blue Hamilton cycle. Run
`python3 replay-total-domination.py` for exact checks of the example
and two deterministic switch-construction runs (including the
protected even-order construction). No priority claim is made.
