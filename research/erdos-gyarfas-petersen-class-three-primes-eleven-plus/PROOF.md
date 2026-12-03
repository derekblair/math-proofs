# Nonregular class-three Petersen covers at every prime at least eleven

**Theorem.** A finite connected regular or nonregular Petersen cover of nilpotency class at most three has a simple dyadic cycle if its nonabelian odd Sylow components occur only at primes at least eleven. This extends the [graded transfer and characteristic-23 case](../erdos-gyarfas-petersen-class-three-prime-twenty-three/PROOF.md). The only new primes to check are 11, 13, 17 and 19.

Keep the earlier normal Sylow-2 lift and localize to the two-generator theta. Use the class-two theorem if the local group has class at most two. Otherwise select a class-three Sylow P and its faithful transitive component action, with stabilizer H. Under the Lazard correspondence write X,Y for the generator logs, C=[X,Y], D=[C,X], E=[C,Y]. Choose a nonzero linear functional on γ₃(P)/pγ₃(P), with values A,B on D,E. Let L be the image of H in P/Φ(P); it is a line or zero. The literal loops all close in the universal class-three quotient, hence in the full local group. The replay checks linear and quadratic detection modulo p and cubic detection by (A,B) for every same-site phase difference in the chosen loop. Thus each of these differences is nonidentity in the selected Sylow.

As usual, grade-one differences can fix a starting sheet only if their exponent direction modulo p lies in L. Grade-three differences never fix, and each grade-two difference has fixed-point ratio at most 1/p. The replay can use the earlier union bound when it already suffices. In every other successful chart there are strictly fewer than p grade-two candidates. If no eligible grade-one difference fixes anywhere, that fact is enough. Otherwise move the reference sheet to one such fixed point and let the normalized log of its discrepancy be the baseline in log H. This change does not change L or the central functional.

For the eligible grade-one differences in one chart the verifier requires their exact rational exponent vectors to be on the same integer line. Normalize each log by its signed p-unit scale, so the abelian coordinates all equal a primitive vector (u,v). This is legitimate in the finite Lie ring because multiplication by a p-unit is invertible and preserves the additive subgroup log H. Let c and f denote respectively the normalized C coefficient and the functional value of the D,E part. Let c₀,f₀ be those two coordinates for the baseline. Choose Q=qₓX+qᵧY transverse to (u,v), with (qₓ,qᵧ)=(1,0) or (0,1), and put k=qₓv−qᵧu and a=qₓA+qᵧB. Along conjugation by exp(tQ), the two transformed coordinates are

    c(t)=c+tk,    f(t)=f−a(tc+t²k/2).

These follow by expanding exp(t ad Q) through degree two. A grade-two log with coordinates (c,f) instead has f(t)=f−atc. All finite calculations reduce coefficients modulo p.

If log H contains no grade-two element with C coefficient a unit modulo p, then subtracting the baseline excludes all degree-one collisions with c(t)≠c₀ mod p, and excludes every grade-two collision. If such an element exists, multiply it by a unit to obtain C+R₀∈log H, with R₀ central: C generates the finite cyclic factor γ₂/γ₃. Write R for its functional value. A grade-one collision would force

    f(t)−f₀−(c(t)−c₀)R = 0 mod p,

because subtraction of the baseline and (c(t)−c₀) times the lifted C would give a central element of log H, which is zero. A grade-two collision similarly requires f(t)−cR=0. If uA+vB is nonzero, the unit-grade-two case is already impossible: its commutator with the baseline would give a nonzero central element of H.

For each (prime, stabilizer direction, central functional), the replay verifies that one literal word works for every eligible baseline, both possibilities for the grade-two subgroup, and every R in the second possibility. It finds some t avoiding all the displayed necessary equations. Thus the associated sheet has no repetition in the closed word. The counts at p=11,13,17,19 are respectively 156,210,342,420 exact directional cases. This leaves primes 3, 5 and 7 for the unrestricted class-three nonregular problem.

Run `python verify.py`. It independently calculates the degree-three logarithm by substituting exp(X)−1 and exp(Y)−1 into the literal Magnus phases, checks the actual closures, and verifies the full finite case coverage. This is not an end-to-end Lean proof.
