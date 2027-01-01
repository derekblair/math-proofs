# Shared low destinations on an ordinary high cycle

**Scope.** The selected order-62, support-29 six-exception chamber from the [pinned local proof](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), with all six degree-nine exceptions having three highs and no lows. The edge-minimal triangle-uncolorable core is F. High, middle and low mean F-triangle codegrees four, three and two, respectively. An 'ordinary' vertex has degree eight. This does not close the high orbit or the conjecture.

**Claim.** Every cycle consisting of ordinary vertices and high edges must have at least two distinct high edges for which the two endpoints share a designated outgoing-low receiver. In particular it has length at least five. For an ordinary high five-cycle, the shared edges require at least two distinct shared receivers.

## Inputs

The [literal link rows and designated-bridge facts](https://github.com/derekblair/math-proofs/blob/57e1b4b94c1fde28b0fac4391cf6d119979fdf4b/research/erdos151-support29-excess6-six9-r2/PROOF.md) give these properties:
- Each ordinary high-bearing vertex has exactly two high neighbors. Its two shared low slots are its designated outgoing-low destinations. The two high neighbors are precisely the witnesses to either low edge; both triangles on the low edge contain one of those incident highs.
- A designated outgoing low cannot enter a high-bearing ordinary receiver. It cannot enter an exception either (no lows). Its receiver therefore has one of the four ordinary no-high link rows.
- In those rows, if two low slots are adjacent, the row must be the unique four-low low-slot-matching type. Its four low slots induce two independent edges. Each low slot has one other neighbor in the middle slots, all four of these neighbors are distinct, and the two middle neighbors corresponding to a matched low pair are nonadjacent.

The replay verifies the last chart assertion and the unique common-low slots of each ordinary high-bearing row.

## Local shared-receiver gate

Consider a high edge ab between ordinary vertices. Let a' be a's second high neighbor and b' be b's second high neighbor. They are distinct and different from a,b, since the high slots at any center are independent. If a and b have a common outgoing low destination w, both slots a,b at w are low and adjacent. Their two matched middle witnesses at w are exactly a' and b': the low a–w has witnesses b and a', and low b–w has witnesses a and b'. The matching chart therefore implies that a',b' are nonadjacent in F. In particular, **if the other high neighbors are adjacent, the outgoing destination sets are disjoint**. This argument does not assume the witness slots are high at w.

Call an ordinary-ordinary high edge shared if its two endpoints have at least one common destination, and unshared otherwise. For an unshared ab, the four destinations sent by a and b are distinct; each gives a triangle on ab with its corresponding outgoing low. The four exhaust the high edge's codegree. There may be additional triangles without such a low on a shared edge; we do not assume their types.

## Coloring extension

An ordinary-only high cycle is a connected component of the high graph, because all its vertices already have both high neighbors on the cycle. All lows it sends have their two triangle witnesses on the cycle through its high neighbors. Suppose there are zero or one shared high edges in the cycle. Remove every unshared cycle high and every low sent from the cycle. The resulting proper subgraph has a triangle-avoiding edge coloring by edge minimality of F. If there is one retained shared high, let c be its color; otherwise choose either color c. Restore the removed highs with color c and the removed outgoing lows with the opposite color. Every triangle involving a restored low now contains a color-c high because its two possible high witnesses lie on the cycle. Every triangle involving a restored high contains one of its restored outgoing lows by the exhaustion for unshared edges. The retained shared high's triangles with no restored edges were already valid. This gives a coloring of F, a contradiction.

Thus at least two cycle high edges must be shared. A high triangle is impossible by independence of high slots. In a high four-cycle every edge is unshared by the local gate (its other two high neighbors are joined by the opposite cycle edge), so that cycle cannot exist.

For a high five-cycle, two shared edges cannot share a receiver if they are adjacent, since the induced graph on low slots of that receiver is a matching. If they are disjoint, the four endpoints occupy all the matching receiver's low slots. In a cyclic labelling the two disjoint edges are equivalent to 01 and 23. Their respective 'other' high witnesses are 4,2 for the first edge and 1,4 for the second. These cannot be four distinct middle slots of that receiver (the witness 4 is repeated, and 1 and 2 are already low slots). Therefore two shared edges on this cycle require distinct shared receivers.

The core's seven-edge bare exceptional high orbits are not excluded; the result restricts any ordinary path/cycle continuation. There is no Lean verification or novelty-priority claim.

## Replay

Run `python3 control.py` with the adjacent files. It checks the exact link facts, each edge in a four-cycle, and each pair of edges in a five-cycle. It does not enumerate candidate cores.
