# Erdős #1160 full explicit tail at a ≥ 384

For every integer a≥384, g(3·2^a)<g(2^(a+2)). This is a further explicit cutoff improvement over 512 in the established eventual theorem of [Li–Qiao v3](https://arxiv.org/html/2610.14509v3). The intervening finite interval is not claimed, nor is Lean verification.

Inherit the sealed 512 proof (SHA d5ae59ae117522b9376b4c5cb2c8ba0227f2c7a16fd23860b57e3c3c7afa042e), including both coprime branches, standard higher-defect count, overlap accounting, and exact BNV presentation inequalities. The previous thresholds a≥240, k≥79, m≥256 still hold: middle m=c>4a/5−1, and low b≥(1−2·.048)a. Slightly improve the quadratic presentation allowance 2m² to (19/10)m². In the exact argument from 1024 the combined terms divided by m² are at most 1 for powers, 1/2+1/(2m) for commutator excess, 1/10 for presentation records, and 1/4 for alternative extra map error. Their sum is <19/10 at m≥256. The abelian extra bit is unchanged.

## Medium

Raise the boundary to ρ₀=6/125. As in 512 use the small block only at x≤7/20 (cubic ≤1/16 and error coefficient <3/20), and the trivial alternating-map count at x≥7/20 (full cubic ≤2/25 and no map error). At a≥384, a^(1/3)≥29/4. For u=c/a≤1−2ρ₀, the normalized small excess is bounded by (3/145)u²−(2/27−1/16)u³, increasing up to one. The naive-head excess is bounded by (2/25−2/27)u³. Exactly D(ρ₀) minus their maximum is 40073533/4893750000>1/123. Relative and presentation quadratic contributions are at most [(29/10)(1−2ρ₀)²+3/5]a², including 19/10 c², and the lower-order remainder fits within a total 3a². Thus the middle log is at most (2/27−1/123)a³+3a².

## Low correlated minimum

For 2≤r≤ρ₀a use the 512 adaptive cutoff mechanism with A₀=384, 240 equal rational rho bands and cutoff floor given by the upward 1/16384-grid square root of 32/A₀. The checker verifies Z²−2ZH>T on every band [L,H] against the exact normalized marker, receiver and sharing upper T from 512. Thus funded ranks d≥Za have the necessary support and sharing slack. Across bands Z/(1−2H)≤927929/1851392<3/5. Since no low base has exponent smaller than (1−2ρ₀)A₀>7³, fixed numerical upper rounding can use b^(1/3)≥7.

Unlike 512, combine both valid low estimates before maximizing over v. With x=d/b, w=W/b, v=V/b, small-block cubic
    C=[x²(1−x)+(1−2x−w²)v−(1−x−w)v²]/2
and map coefficient f=x^(2/3)(x²+(121/288)w²), the grouped map gives C+f/b^(1/3), while the trivial map gives C+x²v/2, each in units b³ and with the same 19/10 b² and one abelian bit. Both are valid at these ranks; the small-block map derivation itself is general in x (its only use for x≤7/20 in the medium was a numerical restriction, not a hypothesis). Take their minimum pointwise.

At each x,w rectangle of mesh 1/1024 let x∈[p,X], w∈[q,W]. Use A=1−2p−q² (retain its sign), B=max(0,1−X−W), Vmax=min(X,W), and F the upward-rounded f/7 (round X^(2/3) by cubing). An exact per-cell upper for the normalized cubic with map correction is
    [X²(1−X)+max_{0≤v≤Vmax}(Av−Bv²+min(2F,X²v))]/2.
The first endpoint bound is increasing throughout x<3/5. The v maximum splits at min(Vmax,2F/X²): below it use (A+X²)v−Bv², above it Av−Bv²+2F. The checker takes a clamped vertex of each concave quadratic, or the correct endpoint according to slope when B=0. In the first interval, replacing a negative A+X² by zero does not alter the maximum because its interval begins at zero. The second interval preserves A exactly. No sampled extrapolation is involved.

Now for each cell use the same eligible rho-band and convex endpoint envelope as in 512. With the cell constant C*, the base bound normalized by a³ is C*(1−2ρ)^3+(19/(10A₀))(1−2ρ)^2 plus the extra abelian bit. The mark upper and split min(2ρ²,1/A₀) are unchanged in form, using the new adaptive maximum Z and A₀. The bound is convex in rho on each piece, and including categorized overhead the exact global upper is 2394252995461/32469952757760<369/5000. All inverse-a terms were frozen upward at A₀; the volume bound continues to hold for all a≥384.

At a=384 the clean-minus-upper log of each of the four absolute demands (old four, low, high defect, middle) exceeds a²/32, exactly checked. After dividing by a² those margins grow because the same positive linear and monotone inverse terms as in 512 remain. Since a²/32>a+2, clean simultaneous sharing holds, and elsewhere the funded bands supply the same factors. Split-markers remain disjoint from no-split targets, and the cyclic target remains unused. This proves strictness for the stated entire tail.

The companion checker is exact rational continuous enclosure, not numerical sampling, isotype enumeration or Lean proof.
