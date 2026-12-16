# Packet-linear auxiliary tests for the concentrated controls

Although the saturated-line argument excludes the concentrated pencil subclass from a real plane, its auxiliary resolution tests have a useful compact exact model. This gives independent ways to verify ambient controls and experiments on their neighbourhoods.

Keep a selected subplane P. In the radial quotient PG(2,3), remove its quotient line. The nine remaining quotient points and their twelve affine lines form AG(2,3). At each of the four directions the ambient tangent triples come from three TD packets of nine rows. A packet row has two free F3 parameters and the four coordinate values are affine functions of them. At a fixed tested line of P, a transversal parallel class uses one tangent triple per off-line contact and covers all 27 exterior literal points.

## Forcing the packet counts

If the tested line is radial, its excluded direction contributes nothing. The other three directions each contribute three chosen tangents. For an affine exterior point, the sum of the chosen packet counts along its three lines is three, because each chosen row covers exactly one literal point in that group. The assignment of one row per packet is the only real solution with those directional totals. The difference of two solutions can be written as a sum of three mean-zero functions, each constant on lines of one direction. Different directions give orthogonal functions, since every two such lines meet once. Thus their sum cannot vanish unless each does.

If the tested line does not pass through O, the transversal uses an O-tangent covering an entire exterior group g. No other chosen packet can contain g. In each of the four directions, two off-line literal contacts are available. The unique packet solution is one row from each of the eight affine lines avoiding g. The same orthogonal-functions proof applies to the difference from that explicit solution. A full resolution uses one row of each allowed packet tangent and one transversal at each of the nine choices of g.

## Linear equations plus exact cover

For a radial test introduce two F3 parameters per active packet; there are eighteen variables. At each of the nine exterior groups and each of the three included direction groups, three packet values must be different. In F3 this is equivalent to their sum being zero and the first two values being unequal. Thus the choices satisfy twelve affine equations and twelve simple inequations.

For a nonradial test, repeat for each selected g. There are sixteen parameters on eight packets. At the eight uncovered exterior groups the same three-value conditions apply. At each of the four direction groups the two values must be the complement of the one excluded by the tested line. This is equivalent to their sum being minus the excluded value and the two being unequal. Again there are twelve affine equations and twelve inequations. Gaussian elimination, free-coordinate enumeration, and a final 81-column exact cover decide each complete resolution test.

## Exact controls

The standalone replay `packet_gates.js` checks all thirteen individual line tests for each of the four selected subplanes of the literal PG(3,3) fixture. Each has exactly 648 parallel transversals and a full resolution. It also enumerates every possible replacement of a single TD packet, using the other 71 affine TDs on its fixed named groups. For each altered packet, select a different base plane and one of its three matched directions for which the changed packet is included. All 923 alterations fail this one requisite resolution test. Among the 923, 416 have no parallel class at all, 351 have 72, and 156 have 216. This further illustrates why merely finding one class is inadequate. Independent literal tangent enumeration matches the linear class counts on radial and nonradial examples. A literal 715-subset check also counts 13 subplanes through O in the projective and slope-perturbed controls, with four through each radial line.

These exact tests concern the fixed concentrated fixture and its single-packet alterations, not the spatially unrestricted pencil search. The stronger actual-plane exclusion of any concentration is the separate short line-load argument in [no-concentration proof](NO-CONCENTRATION.md). [Existing geometry PR #165](https://github.com/derekblair/math-proofs/pull/165). [Tomar’s auxiliary resolution definitions](https://hexagonmath.org/pdf/2611.00389v1).
