# Fourth powers force odd split valuations near a possible primary Erdős #366 witness

Let sk(N) be the canonical squarefree kernel of N, namely the product of primes of odd valuation. For every integer t≥2, sk(t⁴−1) contains a prime 1 mod 4 except at t=7, whose predecessor 2400=2⁵·3·5² is not 2-full. Also sk(t⁴+1) always contains a prime 1 mod 8. In particular no primary Erdős #366 witness can have a fourth-power successor when the lower number's squarefree kernel lacks primes 1 mod4. This does not assume a bound on the successor's canonical cube-free coefficient; the successor need not be a cube.

## Minus sign: exact Pell and Ljunggren transfer

Write t⁴−1=(t²−1)(t²+1), with gcd dividing 2. Every odd p|t²+1 has order 4 at t, so is 1 mod4. If sk(t⁴−1) has no such prime, the odd part of t²+1 is a square. The whole t²+1 lies between successive squares t² and (t+1)², so t is odd, v2(t²+1)=1, and t²+1=2y². All positive solutions of t²−2y²=−1 are (t,y)=(U_{2k+1},V_{2k+1}) for k≥0, where U_n+V_n√2=(1+√2)^n, using the norm-one generator 3+2√2 or the standard negative Pell parametrization.

Because the conjugate of 1+√2 is −1/(1+√2), a direct product or hyperbolic expansion gives:
- if k even, t−1=4V_k V_{k+1} and t+1=2U_k U_{k+1};
- if k odd, t−1=2U_k U_{k+1} and t+1=4V_k V_{k+1}.
In either regime t²−1=8U_kV_kU_{k+1}V_{k+1}. Let j be the odd index among k,k+1. V_j is positive odd by the recurrence mod2, and U_j²−2V_j²=−1. Thus each p|V_j is 1 mod4 (U_j²≡−1). The factor V_j is coprime to the other three Pell factors: U_j coprime to V_j by norm; adjacent U has form ±U_j+2V_j, while adjacent V has form U_j±V_j (up to sign). Since V_j is odd and divides t²−1 it is also coprime to t²+1. Therefore every valuation at a prime of V_j is precisely its valuation in t⁴−1, and the absence of odd split valuations forces V_j to be a square.

The exact solutions of X²+1=2Z⁴ in positive integers are (1,1) and (239,13) by Ljunggren, with independent simpler proof of Steiner and Tzanakis, J. Number Theory 37 (1991), 123–132, p.123, https://users.math.uoc.gr/~tzanakis/Papers/LjunggrenEq.pdf. Apply this to U_j and √V_j: V_j=1 or169. Monotonicity and the first terms give j=1 or7, hence k in {0,1,6,7}. Then t=1 (excluded), 7, 47321, or 275807. The latter two have v5(t⁴−1)=1 and v17(t⁴−1)=1 respectively, verified independently. At t=7, sk(2400)=6, the genuine lone exception, with v3(2400)=1.

## Plus sign and exponent-width corollary

Every odd p|t⁴+1 has order 8, so p≡1 mod8. If that number has no such odd valuation, it is a square for even t, impossible between (t²)² and (t²+1)². For odd t its valuation at 2 is 1, so t⁴+1=2y², impossible for t≥2 by the classical Fermat quartic; see D. Poulakis, Acta Arith. full primary PDF, stated classical list at https://www.impan.pl/shop/en/publication/transaction/download/product/87777#page=3. This proves the plus assertion.

Let e≥1 and v2(e)=u≥2. Absorb the odd part of e into A=a^(e/2^u). For a^e−1=(A⁴−1)∏_{j=2}^{u−1}(A^(2^j)+1), all displayed factors have disjoint odd prime support (a shared odd prime would give both −1 and 1 for one power). The first contributes a prime 1 mod4 at odd valuation unless A=7, in which case v3(a^e−1)=1 because the exponent of A is a power of 2, and the predecessor is not 2-full. Each later factor is a fourth power plus one, whose nontrivial split witness has exact order 2^(j+1) at A. Hence if a^e−1 is 2-full, sk(a^e−1) has at least u−1 distinct primes 1 mod4, with the stated exact-order certificates for all but the first. For a^e+1 the same plus argument applied to A^(2^(u−2)) gives a prime of exact order 2^(u+1) at A with odd valuation, without a fullness premise.

Exact sanity checks are in erdos366-fourth-power-split-control.py and do not replace either cited quartic theorem. A targeted search found the component classical quartics and many works on Pell squares, but did not identify a prior statement of the odd-kernel classification; no priority claim. Prior #236 used cube-free (mod3 valuation) defects and is different from this squarefree (mod2 valuation) theorem. No Lean or full #366 claim.
