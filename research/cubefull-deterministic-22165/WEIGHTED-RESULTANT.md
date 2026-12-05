# Uniform original first-shape continuation for p < deficit < pq

This optional continuation applies ONLY in original order p<q
(never to a recovered class-3 transpose). No global rate is asserted
in this note. Fix bidegree (p,q+1), selected common cusp with normalized
contact d0-δ, d0=2pq+p, and p<δ<pq. Let v=a_q, b=b_q, a=a_p,
and e=b_p. At this cusp the uniquely top slot is e^p v^(q+1);
replacing s copies of e by a, and t copies of v by b, decreases
the normalized weight by q*s+p*t. Thus the usual two-dimensional
collision kernel and the remaining high coefficients give precisely

    G = F0(α v+γ b) + H,
    H = sum_{q*s+p*t<=δ} β_(s,t) a^s e^(p-s) v^(q+1-t) b^t .

Indeed all collisions are the two gap shifts of weights pq,pq+p,
both below d0−δ; their kernel consists of those F0 multiples.
All slots of deficit ≤δ have s<p and t<q. Distinct such slots
have distinct defects, because q(s−s')=p(t'−t) would force
s−s' a multiple of p, impossible unless both differences are zero.
The unique slot of exact deficit δ must therefore have β nonzero.

By divisibility of H by v², reduction at the signed gap F0=σ
gives v|γ when γ!=0; if γ=0, dividing the equation by v still
gives v|α. More exactly, the latter divisibility is at least
v^(q−floor(δ/p))|α from the greatest t, and this exponent is ≥1.
If α=γ=0, the whole auxiliary H has a nonconstant common monomial
factor in e,v, since e exponents are ≥1 and v exponents ≥2.
This cannot be the retained irreducible high component. Thus
recover v through the same presieved smooth-divisor gate x_q<R,
then scan literal e at exponent y_p. No high prime-power modulus
assumption beyond the prior finite branches is introduced here.

After fixing positive (v,e), form the exact two-variable polynomial
K(a,b)=σ(α v+γ b)+H(a,e,v,b). The unique deficit-δ term cannot
be constant or linear b because δ>p. It remains nonzero after
the specialization v,e>0, distinct monomials preserve distinct
(a,b)-exponents, and the two low corrections cannot cancel it.
Assign positive weights q,p to a,b. Then K has weighted degree
δ<pq. The fixed signed gap F=U a^p−V b^q−σ has weighted degree
pq and is irreducible over C(b)[a]: choose a complex simple zero
b0 of V b^q+σ, possible since V!=0 and σ!=0; the prime b−b0 in
C[b] is an Eisenstein prime for F, with U a nonzero constant.
The polynomial is primitive over C[b]. If F divided K over
C(b)[a], Gauss would give divisibility over C[b][a]; weighted
degree is additive on nonzero products over a field, contrary
to δ<pq. Thus their resultant eliminating a is nonzero. For
deg_a K=0 one may simply take K itself as the univariate.

The fixed-size Sylvester determinant has entries polynomial in b
with bounded degree and O(log X)-bit integer coefficients; all v,
e,U,V and cleared initial coefficients have height X^O(1).
Hence its univariate output is nonzero of fixed degree and
O(log X) bits per coefficient. Every integral gap solution b is a
root, and every positive integral root in the relevant box can be
recovered by the completely exact forward-difference method in
NEAR-Q-2P.md. For each integer b, (V b^q+σ)/U must be a positive
integer and a perfect p-th power; its unique positive root is the
only possible a. Check G, F0 and full box/membership literally.
The total cost is c+y_p under x_q<R, with the previous q/d0
same-cusp moment as independent initial fallback because the
smallest deficit above p is q. Deficits ≥pq have the stronger
commensurate moment bound pq/d0 without this recovery.

Full and exactly-p contact remain separate analytic branches.
The third selected bidegree (p,q+2) also has its own full-contact
quadratic rule; no inference from the uniform result extends to it.
