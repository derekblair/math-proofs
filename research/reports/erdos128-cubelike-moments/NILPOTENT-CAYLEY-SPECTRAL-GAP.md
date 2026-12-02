# A uniform explicit gap for triangle-free graphs with a nilpotent transitive action

Use k=7/50 and the effective certificate constant C from the
[quantitative stability proof](HIGMAN-SIMS-STABILITY-RATE.md).
No triangle-free graph admitting a transitive nilpotent group
of automorphisms has q_min(G)/N≥k−10⁻³²/C. This includes every
triangle-free Cayley graph on any finite nilpotent group, without
an exponent or abelianness restriction.

More generally, in that spectral band every automorphism group
acts on a well-defined 100-class template through a homomorphism
to Aut(Higman–Sims), and a transitive group induces a transitive
image. Thus a transitive group whose order is not divisible by
100 also cannot occur in this band. The constant is very
conservative. Written proof only; no Lean or independent review.

## Approximate template, exact action

Use the **unbalanced** template from the quantitative proof:
100 independent classes with weights at least 1/200, base
Higman–Sims, and at most Z=2000e≤2·10⁻¹³ of ordered pairs
disagreeing with the graph, where e=√(CΔ)≤10⁻¹⁶. For exact
equality the same statements hold with Z=0 by the
[equality theorem](HIGMAN-SIMS-EQUALITY.md).

Call a vertex good if its normalized row Hamming distance from
the template is at most 1/1000. The bad vertex fraction is at
most b=1000Z≤2·10⁻¹⁰. Two good vertices in the same
template class have graph row distance at most 2/1000.
Good vertices in different classes have graph row distance
at least 1/200−2/1000=3/1000, since distinct Higman–Sims
rows differ on at least one template class.

Let g be any automorphism of the original graph. For each
template class i choose x in i with x and gx both good.
This is possible because the excluded fraction is at most
2b<1/200. Graph row distance is invariant under g, so all
such choices in i land in a single template class π_g(i).
Different source classes land in different target classes
by the same separation bound. Thus π_g is a permutation.
For compositions choose x with x, gx and hgx all good;
the excluded fraction is at most 3b<1/200. This yields
π_hg=π_hπ_g.

To see that π_g is a base graph automorphism, suppose the
base adjacency of i,j changes. Choose independent x,y in those
classes with x,y,gx,gy all good. The ordered-pair mass of such
choices is at least (1/200−2b)². Each of these pairs has either
its original or its translated adjacency inconsistent with the
template, because g preserves actual adjacency. The union of
the two disagreement events has mass at most 2Z, smaller than
(1/200−2b)². This contradiction proves the assertion.

If a subgroup is transitive on the original vertices, for each
i,j send a good vertex of i to a good vertex of j; its image
under π sends i to j. Thus the induced action is transitive
on the 100 classes. Orbit–stabilizer gives divisibility by 100.

## Higman–Sims has no nilpotent transitive automorphism subgroup

Suppose a finite nilpotent group acts faithfully and transitively
on 100 positions. It is the direct product of its Sylow groups,
and any point stabilizer splits over the same direct factors
(each primary component of an element is a suitable power).
Its action on point cosets is then the product of transitive
actions on 4 and 25 positions for the Sylow 2- and 5-groups.
Any other prime has orbit index one and acts trivially. Take
the faithful permutation image for each factor.

Every transitive p-group on p² positions contains a regular
abelian subgroup. Indeed a nonidentity central element of
order p fixes no point in a faithful transitive action.
Its orbits form p blocks of size p. The induced transitive
p-group on those blocks contains a p-cycle; lift it to g.
Together with the central element, g generates an abelian
group transitive on both the blocks and within each block.
An abelian transitive permutation group is regular, since
every element fixing a point fixes all points.

The product of these two abelian subgroups would act regularly
on the 100 positions. Applied to an automorphism group of the
Higman–Sims graph, this would be an abelian Cayley realization,
ruled out by the [two Sylow-5 character obstructions](HIGMAN-SIMS-EQUALITY.md).
Consequently no nilpotent transitive action is possible on the
template, completing the gap proof.
