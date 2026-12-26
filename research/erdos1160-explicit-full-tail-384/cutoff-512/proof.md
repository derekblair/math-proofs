# Erdős #1160 full explicit tail at a ≥ 512

For every integer a≥512, g(3·2^a)<g(2^(a+2)). This improves the explicit 1024 cutoff; the eventual statement is established by [Li–Qiao v3](https://arxiv.org/html/2610.14509v3). Neither the remaining finite gap nor a Lean formalization is claimed.

Inherit the sealed 1024 proof (SHA 8910a03dc51c99c14174e3fcb6b70aa80523981420b6b6e5d9b6082fc831f616), its structural chart and overlap bounds, and its primary BNV presentation upper with 2m² quadratic term over both allowed coprime source branches. All prerequisites remain true: a≥240, k≥79, and the actual centralizer exponent m>4a/5−1≥256 in the middle; the low marked-base exponent b=a−2r also satisfies b≥256. The 4096 clean and old-four overlap mechanism is unchanged.

## Medium: eliminate the large-head map error instead of estimating it

For m=c the actual fixed centralizer exponent, retain BNV normalized variables x=R/m,w=W/m,v=V/m and B=1−x. The small-block cubic is C=[x²B+(1−2x−w²)v−(B−w)v²]/2, and map error coefficient f=x^(2/3)(x²+(121/288)w²). Use this only if x≤7/20. There C≤1/16 and f≤3/20, the latter by the old monotone bound at x=7/20 with w≤1−x and cubing.

For x≥7/20, use the trivial alternating map bound binomial(R,2)W, without any block error. It replaces the small-block map's leading term R²(W−V)/2 by R²W/2, so the new full cubic is C+x²v/2. Set t=w−v≥0. The two penalties v w²+v²(B−w) become v²B+v²t+vt². Dropping the last two gives
    C+x²v/2 ≤ x²B/2 + (v B²−v²B)/2 ≤ x²B/2 + B³/8.
The final expression has derivative (−15x²+14x−3)/8, nonnegative from x=1/3 to x=3/5 and nonpositive afterwards. Hence it is ≤2/25 throughout x≥7/20. There is no map error for these heads. The same m² power, exact quadratic commutator and counted presentation terms from 1024 fit within 2m², and the abelian extra bit remains.

Set ρ₀=39/1000. In the middle ρ₀≤r/a≤1/10 the inherited deficit D(ρ) increases. Write u=c/a≤1−2ρ₀. Since a^(1/3)≥8, the normalized small excess over 2c³/27 is at most (3/160)u²−(2/27−1/16)u³, increasing up to u=1; the naive-head excess is at most (2/25−2/27)u³. The exact deficit minus their maximum is 156908077/21600000000>1/140. The relative c²+k²/2+cr and the 2c² BNV cost contribute at most [3(1−2ρ₀)²+3/5]a², with linear and categorized costs still bringing the bound to at most (16/5)a². Thus the middle exponent stays below (2/27−1/140)a³+(16/5)a².

## Low: adaptive rank cutoffs with exact correlated rectangles

For 2≤r≤ρ₀a, write ρ=r/a, b=a−2r, A₀=512. Partition [0,ρ₀] into 200 equal closed rational bands [L,H], where overlap at endpoints is harmless. On a band define
    E(H) = H²/4 + 2H/A₀ + (9/8+3/A₀)/(2A₀),
    J(H) = 6/A₀ + 9H/A₀ + 3/(2A₀²) + 1/(2A₀),
    T = 2H−4L²+min(2H,1/(A₀L))+E(H)+J(H),
where at L=0 the minimum is 2H. Here E bounds residual mark costs and J the receiver loss plus a bits of rank-sharing margin, all divided by r a², from the 4096 derivation. The other rank-independent marks are ≤2ρ−4ρ²+min(2ρ,1/r); these give the initial terms of T. Choose Z as max(1/4,H+ceil_mesh sqrt(T+H²)+1/16384), where ceil_mesh is outward rounding on the 1/16384 grid, tested by integer powers. Fund every d≥Za. The exact check Z²−2ZH>T gives the supply strictly above normalized mark and sharing, since rd²−2r²d increases from Za and Z≥H. Also d²≥32a (Z≥1/4,a≥512), so good-form, old-four and share feasibility are exactly the inherited ones. Every inequality was weakened using A₀ in the inverse-a terms and remains valid above it.

For unfunded ranks, x=d/b≤Z/(1−2H) on that band. The maximum across all bands stays below 1/2; hence use the correlated small block C,f for every low unfunded rank. The exact rectangle encloser of 1024 works with x,w mesh 1/768, with v maximized analytically. To keep the relation to ρ, for each cell with lower head endpoint x₀ retain only cutoff bands with x₀≤Z/(1−2H); no valid triple is excluded. Use global marker coefficient M=2+2 max Z+ρ₀/4+2/A₀+(9/8+3/A₀)/4. The joint mark is bounded by Mρ²+min(2ρ²,1/a). As in 1024, split at ρ=1/32, upper-bounding the minimum by 2ρ² before and by 1/A₀ after. For each piece the eligible ρ set is contained in the interval from the earliest still-eligible band boundary (clamped to the piece) to the end of that piece. Both may contain unused points harmlessly. The expression for a cell with enclosers c≥0,f≥0 is
    c(1−2ρ)^3 + (f/8)(1−2ρ)^(8/3) + (2/A₀)(1−2ρ)^2 + marked upper + 2/A₀²+2/A₀³.
It is convex on each containing interval, since each power has exponent at least one on nonnegative coordinates, and all coefficients are nonnegative. Its maximum is at an endpoint, where the checker outward rounds (1−2ρ)^(2/3) on the same 1/768 mesh. The final constant includes BNV abelian one bit and categorized overhead. It shows the exact normalized upper 1959001961633430343416812810953331/26930388052018724864000000000000000 <73/1000, simultaneously for all a≥512. This is exact enclosure over continuous ranges, not sample-and-interpolate.

## Strict join

The clean log ≥(2/27)a³−a−3 exceeds the four absolute demands (unchanged high and old weighted-four, and new middle and low) by more than a²/4 at the endpoint and thereafter by normalized monotonicity as in 1024. Since a²/4>a+2 the required simultaneous multiplier at the clean rank holds. Elsewhere every funded rank already has at least a excess log bits. The established same-rank maximum covers the sum, the split-marker target is disjoint, and the cyclic target remains unused. The exact rational checker certifies these bounds, not a group enumeration or Lean proof.
