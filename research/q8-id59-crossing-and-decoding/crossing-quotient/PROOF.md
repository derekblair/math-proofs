# Marker 59: complete bounded crossing quotient only

Scope is W16/B12, parity 5/7, marker 59 and focal c9 after the
separate signature (3,2,2) exclusion. Rooted coverage and the exact
small-exception classification are inherited from the earlier design
archive `6129b28115c10d85e537eef34f2adfca0852379fd6da5899de469aa8d75e8eaf`
and signature archive
`74904d523bcd851c3dc3a40ac1e99eb70481702fc9a8d3ea9e9dbecf175fbc88`.
This is not a facet decode, terminal/cardinality search, or marker closure.

Marker 59 is selected because the exact pre-existing expanded cost
78,456 is large but the certified representative cap 15,620 is
small; no other marker was searched. Its ordered projected labels
L={0,4}, H={1,2} are preserved separately. A projected Q7 map
is x -> permutation(x) XOR d with d the image of 0, so d must
be in L. The replay exhaustively selects even translations, axis
permutations preserving the full direction-parity vector t, and
both ordered anchor-set tests, finding 48 maps. Each extends by
the same action on both facets while fixing the focal coordinate,
so transports shift, odd boundary, direction and coface constraints.
The maps preserve the literal sixty-boundary roster. Root degree,
joining edges, leaf sets and all residual permutations transport
bijectively; therefore the raw count lifts by orbit cardinality.

Exhaust the 14 boundary representatives only. For every stem compare
the rooted perfect matcher to literal residual permutations; verify
distinctness, nine edges and the odd endpoint mask of every actual
crossing. Recompute D independently via literal square incidence
for all actual crossings. The actual 30 crossings (20,160 direct
checks of Q7 squares) partition into literal orbits under each
boundary stabilizer, checked for complete coverage and no overlap.
Eleven boundary representatives have no crossing; representatives
10 and 12 each have six crossings (four stabilizer orbits), and
representative 40 has eighteen (four stabilizer orbits). At 40,
two orbits consisting of nine crossings fail the independent axis
incidence lower bound: with b_i equal to the crossing count plus
D incidence on axis i, an overlap of u=(32−|D|)/2 squares needs
max(0,(9−b_i)/2) uses of i but can contribute no more than u per
axis or 2u over all axes. No other crossing is rejected.

The remaining exact crossing representatives number ten:
four at u=1, five at u=2, one at u=4. They lift to respectively
72, 60, 12 exact crossings; 36 expanded crossings fail the axis
lower bound. Identical aggregate counts to marker 55 do not
identify their ordered facet constraints (marker 55 has four
lower anchors and no upper anchor). Every exact remaining
representative is printed in pilot.log, and no decoder is invoked.
