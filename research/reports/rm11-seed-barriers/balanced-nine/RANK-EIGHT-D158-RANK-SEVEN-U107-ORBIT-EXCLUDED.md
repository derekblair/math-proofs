# Rank seven: the u107 short orbit is excluded

Within the 31-point, minimum-ten branch of the balanced nine-variable
nonlinearity-242 problem, the signed short orbit with unsigned spatial sites
0,1,2,4,8,16,32,62,64,65 and all signs positive cannot occur. It is the
u107 orbit from the earlier signed short catalogue. This closes one of the
27 short orbits by written algebra and exact external computation, not by
Lean. It does not rule out the other short orbits or solve the conjecture.

## Completion below fifteen occupied spatial fibres

The [previous projection reduction](RANK-EIGHT-D158-RANK-SEVEN-U107-AT-MOST-FOURTEEN-FIBRES.md)
and its prerequisites dispose of 15 or more occupied spatial fibres.
Because the 21-site opposite half has affine rank seven, its projection
along the two-dimensional space L has rank five, so it occupies at least
six fibres. Every channel choice below is a necessary condition, including
the earlier exclusion of clean peripheral channels.

Start with q singleton fibres and add a total of 21-q extra physical sites.
An exceptional fibre replaces one of these singletons by one of four
ternary order-four Walsh support types: two active channels with one extra,
three with two extras, one or four with three extras. A dynamic program
starts at zero excess, tracks the number of such fibres and the reductions
in the four inverse support sizes. It sorts the three peripheral coordinates
only; every active channel mask is again allowed at the next step. This
does not discard a class because all three peripheral targets are identical.
The control script independently enumerates low-cost inverse sizes and
checks all 81 local ternary rows. The principal zero/one spatial support
sizes cost 30/17 respectively; otherwise the low-cost enumeration and
Walsh congruences give conservative necessary costs.

There are no admissible cost profiles at q=6 or 7. At q=8 or 9 every
profile has a cost-two peripheral channel of inverse size eight. The 60
possible masks are affine three-flats. A projection containing such a flat
and at most one other point has rank at most four, not five.

For q=14,13,12,11,10 the numbers of cost profiles are 20,40,63,38,39.
The support join fixes the two cheapest signed-spectrum dictionaries first.
For each exceptional local topology, two fixed support masks partition the
spatial sites into four classes by membership. The exceptional label of
each site determines its class. Exactly the sites left in the class shared
by both masks are the common singleton fibres. Unused sites in neither
mask are allowed. The solver enumerates all such assignments and checks
the remaining two masks. A candidate fourth mask may be tested by
enumerating its spatial signings and checking the forward Walsh support,
which is equivalent to inverse spectral enumeration over F3. The solver
only needs nonzero supports, not the consistency of their signs.

The only cost profile surviving that necessary support test has q=10,
inverse sizes (9,8,8,8), and costs (6,2,2,2). There is no need to solve
a further signed phase system.

## Unsigned obstruction at ten fibres

The three size-eight peripheral masks are affine three-flats. Two
distinct affine three-flats have at most four common elements, and so a
union with at most ten sites forces all three to coincide in a single flat
F. The remaining two occupied sites a and b are outside F. At each of a
and b only the principal channel is active, whose order-four inverse
has all four physical sites active. Hence exactly eight physical sites
lie outside F, leaving thirteen physical sites over F.

Let D be the direction space of F. Rank five implies that the two
outside differences, based at any point of F, are independent modulo D.
In particular a+b is not in D. There is a nonzero quotient character
that annihilates D and takes opposite signs at a and b. For this
character the contributions from a and b cancel and the thirteen sites
over F contribute with the same sign. The unsigned opposite Walsh
coefficient has magnitude thirteen. This contradicts the existing bound
of eleven even before charging the short half's coefficient. An independent
enumeration of the 645,120 rank-five spatial patterns gives zero satisfying
the quotient inequalities.

Run `bash replay-rank7-u107-small-projection.sh` for the exact cost profiles,
the support joins, and the independent ten-fibre check. The earlier
projection, clean-peripheral and catalogue results are separate prerequisites.

The recorded 200-scope log is the completed first support pass before
affine-rank pruning, with its baseline source retained. The independent
check repeats the sole surviving scope with the other tie order and the
affine-rank filter (26,880 surviving support layouts in both passes), then
runs the separate unsigned check. The replay script offers two orientations
for all 200 scopes; a second full inline replay was interrupted, so it is
not part of the recorded verification claim.
