# Dyadic cycles in finite metabelian Schreier dipole covers

**Theorem (written plus exact replay).** Let a two-generated
metabelian group G=⟨x,y⟩ act on its right cosets H\G, with finite
index [G:H]. Make a bipartite graph with left and right copies of
H\G; left Hg is joined to right Hg, Hgx and Hgy. Assume the three
neighbors are distinct for every Hg. Then this simple cubic graph
contains a simple cycle of length a power of two.

Regularity of the action is not assumed. One may pass to the
faithful finite permutation image of G: the kernel is contained in
H and this does not change the marked graph. This is a statement
about metabelian monodromy, not about all cubic or all bipartite
graphs. No uniform dyadic length or end-to-end Lean proof is claimed.

## Exhaustion and strict descent

If any counterexample exists, choose one with the smallest [G:H].
Write A=[G,G] and let the marked abelian quotient be B=G/(HA);
the abelian fiber over it is F=A/(H∩A). Treat this B as a marked
quotient of Z². The following lemmas exhaust the possibilities.

1. The [one-point abelian quotient](base-one-affine/PROOF.md) is
   excluded by the derived-transitive affine dipole theorem.
2. For [|B|>49](long-marked-reduction/PROOF.md), the rank-one
   lattice/palette reduction, the affine slope theorems, and the
   order-two and order-three torsion bands exclude the quotient.
   The [exact census](long-marked-reduction/census/README.md)
   proves all orders 28–49 and lists the remaining 112 marked
   kernels. Palette changes identify exactly 33 residual orbits.
3. The [weak-theta geometry](long-marked-reduction/weak-theta/README.md)
   gives, in 27 of those orbits, three internally disjoint arms
   of equal dyadic length between two different marked vertices.
   Their lifts are affine bijections between the two abelian
   fibers. If two meet at the same output for a common input, the
   two arms form a simple dyadic cycle. Otherwise the three arms
   contract to a proper cubic bipartite dipole on those two fibers.
   Compared with one arm, the other two are affine permutations
   with commuting linear parts, so generate a metabelian group
   (the translation subgroup and the linear image are abelian).
   Each connected component is a Schreier dipole in the same
   family and has strictly smaller shore size, at most |F|<[G:H].
   Hence there is a simple dyadic cycle in it by minimality.
   Distinct arm types have disjoint projected interiors and every
   prefix along a single arm is a bijective transport; this lifts
   its simple cycle to one of length multiplied by the dyadic
   arm length, still simple and dyadic. Thus none of the 27
   orbits occurs at the minimum. The extra unconditional
   [larger residual](long-marked-reduction/larger-residual/README.md)
   case proofs are not required for this descent.
4. Of the six remaining markings, [C2×C3 order six](long-marked-reduction/order-six/PROOF.md),
   [Heawood order seven](long-marked-reduction/order-seven/PROOF.md),
   [order five](long-marked-reduction/order-five/PROOF.md),
   [cyclic four](long-marked-reduction/cube-cyclic-four/PROOF.md),
   and [Klein four](long-marked-reduction/cube-klein-four/PROOF.md)
   are excluded unconditionally. The only other marking is the
   two-row order-two quotient, with x as the repeated label and
   y interchanging rows.

## Closing the order-two marking

Choose a coordinate gauge so that one row-switch edge has identity
fiber map. The repeated mark has the same linear automorphism T on
both rows, the other switch has linear U, and UT=TU; these come
from exponent windings in HA and stabilizer conjugation on the
abelian derived fiber. Its translations within each row are a,b.
The derived subgroup is transitive in each row because A acts by
all fiber translations. The graph is proper by hypothesis.

The characteristic 2-primary subgroup of the fiber can be removed:
an affine return over a simple cycle of the odd shadow has a point
of dyadic return period, by averaging over the odd-order part of
the affine permutation of the finite 2-primary fiber. A projected
parallel pair of distinct edge labels is an alternating 2-walk;
its dyadic lift has at least two laps because the original graph
is proper. Distinct projected positions and the exact return period
prove simplicity. It is therefore enough to consider odd fibers.

Put J=(T−I)F. [Trivial](long-marked-reduction/order-two-partial/README.md),
[prime-size](long-marked-reduction/order-two-partial/prime-image/README.md),
and [large-image](long-marked-reduction/order-two-partial/large-image/README.md)
proofs exclude |J|=1, every prime size, and every odd size at least 27,
respectively. The [small composite spectral proof](long-marked-reduction/order-two-partial/composite-spectral/PROOF.md)
excludes sizes 15,21,25. The [size-nine exact atlas](long-marked-reduction/order-two-partial/image-nine/README.md)
excludes the sole remaining odd cardinality 9, including arbitrary
odd ambient fibers and every automorphism on the displacement image.
This exhausts order two and contradicts the choice of a least
counterexample.

## Extension beyond metabelian monodromy

The [normal 2-subgroup transfer](normal-two-transfer/PROOF.md) gives the same dyadic-cycle conclusion whenever the second derived subgroup of the finite marked group is a 2-group. It includes nonregular covers of genuinely nonmetabelian groups. Independently, every proper edge-coloring of a smallest cubic bipartite counterexample has faithful monodromy with trivial normal 2-core.

## A separate wider-solvable result

The [wide-marked strip theorem](wide-solvable-strip/PROOF.md) gives a dyadic cycle bound for arbitrary finite solvable derived length, under an explicit abelianization marking condition. It goes beyond metabelian and normal-2-by-metabelian monodromy, including a checked odd nonmetabelian example; it does not cover all solvable markings.

## Lean proof checkpoints

The [Lean checkpoint bundle](lean-checkpoints/README.md) formalizes the collision-certificate soundness engine, one actual size-nine displacement arithmetic profile, concrete finite affine fixtures, and general affine algebra steps. It also checks the strict natural-number descent and the simple-cycle lift given the requisite equal-arm fiber charts. The order-two algebraic proof from pointwise affine comparisons and derived transitivity to trivial linear part is kernel-checked separately. The full atlas, group-coordinate reductions and end-to-end theorem remain outside this formal checkpoint.

## Verification and scope

The citations above are source-first proofs with exact arithmetic
replays; they give the relevant assumptions and local replay commands.
In particular the graph transfer is not merely a bounded search
over graph orders: each checked coefficient diagram represents an
arbitrary finite abelian fiber and a stated arithmetic hypothesis.
The finite marked quotient census and some auxiliary affine orbit
and word lemmas are kernel-checked in Lean, but the entire proof
has not been dependency-closed in Lean. The unrestricted
minimum-degree-three Erdős–Gyárfás conjecture remains open.
