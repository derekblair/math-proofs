# At most three reciprocal bridges in exceptional profile (9,9,10,10)

This checkpoint concerns the selected-minimal order-62 support-28
reduction in the Erdős #151 investigation. It does not exclude the
degree profile, only its four-or-more reciprocal-bridge architectures.
The prior adjacent case has at most two. For nonadjacent degree-ten
exceptions, the prior five-P removal reduces the larger shared group to
size at most four. P4-PROOF.md proves a three-bridge P4 exhausts all
bridges and identifies the only remaining possible four-bridge case.
That case requires a P3 in the group shared by the two degree-ten
exceptions and exactly two narrow groups each consisting of a bridge,
with parent pairs forming a matching between the two degree classes.
Both degree-ten parents have all five high slots used; therefore
exceptional edges meeting those parents can only be low or mid.

D4fit.js instantiates the previous signed packet and typed-completion
algorithm with that architecture. The packet packer additionally applies
reciprocal-path.md: the odd P3 must have distinct external receivers,
and the two even paths must have nonadjacent external receivers. These
necessary conditions depend on the exact pair of low receivers of every
high ordinary vertex. Before recording a seed, all known neighbors at
each degree-ten parent must inject into one of that parent's compatible
protected charts. The exact injection preserves every positive and
negative edge already imposed and respects signed slots. It ignores
unknown pairs; it is merely a necessary condition. The typed completion
provides the actual exclusion for remaining seeds. The two packet orderings
give identical labeled seeds, and the two completion modes both have
zero cap and whole counts in each signed configuration. The positive
Fano control passes in both completion modes for each family.

d4_audit.py independently enumerates exact degree-twin orbits of
all allowed signed underlying exceptional graphs, then checks exact
case IDs, both completions and the positive controls. There are 108
orbits in 14 families, with 50,190 total completion calls at maximum
partial order 21. The reduction and explicit replay are computer-assisted;
there is no Lean claim. A separate proof would still be needed for the
D<=3 branches and the entire conjecture.
