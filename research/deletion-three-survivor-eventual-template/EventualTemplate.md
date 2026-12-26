# Exact eventual witness lengths for the finite three-survivor channel

This addendum strengthens the separate eventual capacity theorem in [PROOF.md](../deletion-three-survivor-finite/PROOF.md). For all sufficiently large n, the optimal one-switch witness has balanced lengths, and the exact two-switch witness consists of three lengths (floor(n/3), nearest integer to n/3, remainder). In residue classes n=3m,3m+1,3m+2 these are respectively (m,m,m), (m,m,m+1), (m,m+1,m+1). Reflection/complement do not change the witness. This selects exact eventual witnesses rather than leaving one-variable minimizations, but does not supply an explicit onset or a result at all missing n. It is not a theorem about ordinary iid deletions and is not Lean checked.

The prior result proves balanced outer lengths for fixed two-switch center j at every n, that all eventual one-switch optimizers are balanced, and that every minimizing center j satisfies j−n/3=O(1). Let t=1/n, q=j/n, l=1−q, and let the outer fractions be a=l/2+z, c=l/2−z. For balanced outer lengths z=0 if n−j is even and z=±t/2 otherwise. Put D=(1−t)(1−2t). In order 000,001,010,011,100,110,111, the nonzero finite two-switch probabilities are
```
[ l(l−t)(l−2t), 3q a(a−t), 6a q c, 3a q(q−t),
  3q c(c−t), 3c q(q−t), q(q−t)(q−2t) ]/D.
```
The omitted outcome 101 is identically zero. They follow from binomial counts of sampled vertices per block. Let R(t) be the optimum balanced one-switch entropy ratio in nats; use q_bal=(1−σt)/2 with σ=n mod 2 and the above formula with a=1−q_bal and c=0, keeping only its four positive outcomes. The preceding proof justifies that choice for sufficiently large n. Define
```
L(t,q,z) = [H(P(t,q,z))−R(t) S(P(t,q,z))]/P010(t,q,z)
```
in nats. It is real analytic on a neighborhood of t=0,q=1/3,z=0 at either fixed σ, since all listed probabilities have positive values there, and the only omitted row outcome is identically zero. Its z dependence is even by reversal.

Exact Taylor expansion to degree 2 gives L_q=L_z=L_tq=L_tz=L_qz=0 at t=0,q=1/3,z=0, with
```
c_*=L_qq/2=(729/8) ln 3−81 ln 2−243/8,
b_*=L_zz/8=(243/8) ln 3−36 ln 2−45/8.
```
The calculation is reproducible without a numeric symbolic library: `python3 jets.py` expands each rational row polynomial and R(t), retains total degree at most two in (t,q−1/3,z), and uses the exact entropy expansion
```
−(p₀+d)ln(p₀+d)=−p₀ ln p₀−(1+ln p₀)d−d²/(2p₀)+O(d³).
```
Every coefficient is tracked as a triple of rationals multiplying 1, ln 2, ln 3. The inputs have only primes 2 and 3 at the expansion point, so all claims are exact, not numerical derivative estimates. In particular b_*>0 by ln 3>13/12 (first two terms in the atanh series at 1/2) and ln 2<3/4 (e^(3/4)>2 by its first three series terms). Also c_*/3−b_*=9(ln 2−1/2)>0 by the integral for ln 2, hence c_*>0.

For u=j−n/3=O(1), letting ε=(n−j) mod 2 and substituting q=1/3+tu,z=±εt/2 gives the expansion
```
L_n(j)=L(t,1/3,0)+t²(c_* u²+b_* ε)+O(t³),
```
uniform for bounded u and the two parity choices. Compare candidates by their leading coefficients, since the term independent of j cancels. If n≡0 mod 3, u=0 has ε=0 and strictly beats all other bounded integer u. If n≡1 or 2, the nearest candidate has |u|=1/3 with ε=1, and the next nearest has |u|=2/3 with ε=0. The former wins by c_*/3−b_*>0, and farther candidates have still larger coefficient since b_*>0 and c_*>0. The prior O(1) displacement estimate bounds every potential minimizing u uniformly, so only finitely many values of u across the residue classes need uniform comparison as t→0. This proves the exact eventual nearest-third center and therefore the explicit capacity formula by the established exact conditional short-row dual construction.
