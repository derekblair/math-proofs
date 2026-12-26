# Rank seven: the u104 short orbit cannot occupy eighteen spatial fibres

This is an additional exclusion in the 31-point, minimum-ten branch of the
balanced nine-variable nonlinearity-242 problem. It lowers the projection
limit for the u104 signed short orbit from eighteen to seventeen fibres;
it does not exclude this entire orbit. The other sign pattern on the same
unsigned ten sites, u107, has a separate whole-orbit exclusion.

The [former projection limit](RANK-EIGHT-D158-THIRTY-ONE-POINT-RANK-SEVEN-PROJECTION-AT-MOST-EIGHTEEN.md)
uses three identical desired frequency sets J={0,1,2,4,8,16} and one
translated by omega=31. Multiplying that channel's spatial signs by the
omega character replaces its target with J without changing its spatial
mask. When the projection occupies only eighteen sites, a clean channel is
impossible, because its inverse weight would be 21.

The order-32 Walsh matrix over F3 has WᵀW=32I. If a projected channel
has inverse weight w and defect d (two per omission, one per extra),
then d≡2w modulo three, because |J|=6. The [low-cost controls](rank7-u104-low-cost-histogram.cpp)
enumerate defective spectra through cost four and record every possible
inverse weight. In q=18, distributing three physical sites beyond the
18 singleton baseline permits eight distinct inverse weight profiles.
The exact low-cost constraints, congruences and budget twelve leave 36
cost profiles. Channel permutation at this stage preserves the necessary
unsigned shape and singleton sign conditions; the shifted channel's
location does not affect the product across all four.

For every profile, enumerate all exceptional fibre masks (one or four
active channels for a physical quartet, two for a double, three for a
triple). Choose the spatial labels of the exceptional fibres using a
cheap inverse support dictionary, and deduce the common singleton core
from the other dictionary memberships. On the quotient characters,
the projected unsigned multiplicities must obey |A|+|B|≤11, with
A(y)=4+sum of the six circuit signs at y. Check these inequalities before
enumerating phases. This is only a necessary condition and is not a
test of the complete Boolean conjecture.

On the singleton core, a four-channel inverse gives precisely one
nonzero physical site if and only if the four signs have positive
product. Undoing the omega modulation fixes the last channel's signs on
that core once the other three are chosen, up to an overall negation.
Enumerate all still-free last-channel signs on exceptional sites, then
test the required defect. Across all thirty-six profiles these give
326,400 exact trials and no compatible signing. The five cases that
reach a phase test contribute 17,280, 13,440, 15,360, 257,280, and
23,040 trials respectively.

Run `bash replay-rank7-u104-q18.sh`. The recorded run is
`rank7-u104-q18-recorded.log`. The attached standalone
`RankSevenU107TenFibre.lean` verifies the local four-channel weight and
singleton-sign facts in Lean 4.34.1, as well as the simple quotient
obstruction used in the u107 result. It was checked with
`lean --trust=0 -DwarningAsError=true --stdin < RankSevenU107TenFibre.lean`;
the compiler record is attached. The profile enumeration, spectrum
dictionaries and end-to-end u104 or u107 reductions are not verified
in Lean.
