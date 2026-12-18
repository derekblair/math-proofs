# Mixed affine families with one primitive local factor

Written proof and exact controls, not Lean-checked. This is a
construction barrier, not an unrestricted solution.

Fix any prime r>=11. When r!=13, (r-1)/2 has a
prime-power divisor n=l^b with phi(n)>=4. Indeed, otherwise
(r-1)/2 divides 12, and the only resulting prime r>=5 would be
5, 7, or 13. Fix such an n and put j=n/l; handle r=13 separately below.
Take any fixed collection of at least two distinct affine
forms P_j(t)=a_j*t+b_j with positive integer slopes and integer
intercepts. There are only finitely many integer t for which:

- the values P_j(t) are distinct odd primes coprime to r;
- at least one prime value is primitive modulo r;
- their product N passes the r-degree Agrawal polynomial congruence.

Unlike the all-primitive theorem, there is no condition on the other
prime residues and no restriction to two factors.

## Local factors in the real subfield of prime-power degree n

Choose the primitive index i and set q=P_i(t), m=N/q. As before
u=x-1 in the cyclotomic field over F_q has order dividing m-q^e,
where e is chosen with m=q^e modulo r. The full norm of u is r,
so gcd(q-1,m-1) is a multiple of ord_Fq(r).

In the characteristic-zero cyclotomic field choose the unique
subgroup H of index n in the Galois group. It contains -1,
as its order (r-1)/n is even. Let

    gamma = product_(a in H) (zeta^a - 1).

This is an algebraic integer in the real subfield of degree n.
All of its conjugates are positive, by complex-conjugate pairing;
their product is r. The automorphism sigma induced by the
primitive residue q generates the degree-n quotient. If gamma
were fixed by sigma^j, it would belong to the degree-j subfield;
its absolute norm in the degree-n field would then be an lth
power of an integer, contradicting the prime norm r. Thus
gamma'=sigma^j(gamma) is distinct, and gamma'^s-gamma^s is
nonzero for every positive integer s.

Over the local finite field, the reduction g of gamma is the norm
of u onto F_(q^n), because the conjugation powers q^(n*k) enumerate H.
It is nonzero, and g'=g^(q^j). Hence b=g'/g is a power of u with order
dividing Phi_n(q)=(q^n-1)/(q^j-1), so its order divides both
Phi_n(q) and m-q^e.

## No common complex root, even when some cofactor values are negative

Use z=P_i(t) as variable and write the cofactor polynomial as
M(z)=product_(j != i) P_j((z-b_i)/a_i). Its coefficients are rational.
If M(1) != 1, the full norm gives effective finiteness as before:
q divides r^|D|-1 for the nonzero integer D=a_i^(k-1)*(M(1)-1).

Assume M(1)=1. Each factor is c_j*(1+mu_j*(z-1)), where c_j is
its nonzero value at z=1, mu_j is its positive slope in z divided
by c_j, and product c_j=1. Some c_j, hence some mu_j, may be
negative. Each mu_j is nonzero.

If all mu_j=1 then all factors are proportional to z. With
q and P_j(t) distinct primes, the identity
a_i*P_j(t)=a_j*q implies q divides a_i, which already leaves only
finitely many q.

Otherwise define for 0<=v<2 the function

    L(v)=sum_(j != i) log(1+2*mu_j*(mu_j-1)*v).

All log arguments are positive: 2*mu_j*(mu_j-1)>=-1/2 for real
mu_j. At least one coefficient is nonzero, so L is strictly
concave. Also L(0)=0. For any complex z with |z|=1 and z != -1,
L(1-Re(z)) is exactly log(|M(z)|^2), since product c_j=1.

Suppose the integer polynomial F_e(z)=a_i^(k-1)*(M(z)-z^e)
has a common root with Phi_n. It then vanishes at every primitive
nth root, because Phi_n is irreducible over Q.
At each such root omega we have |M(omega)|=1. Among these roots
are two distinct positive values v_1<v_2<2 of 1-Re(omega), since
phi(n)>=4 gives at least two distinct complex-conjugate pairs. Thus L(0)=L(v_1)=L(v_2)=0, contradicting
strict concavity. Therefore the integer resultant Res(Phi_n,F_e)
is nonzero.

As in REAL-SUBFIELD-RESULTANT.md, the order of b divides the
absolute resultant D_e. Consequently q divides the fixed
nonzero algebraic norm of gamma'^D_e-gamma^D_e. The finite union
over the choices of primitive index, residue q mod r, and e
proves the theorem. It applies even to hits in the N^2=1 class;
it is not a claim that all hits have been excluded.

## The remaining r=13 case

Here the real subfield has degree 6. Use two possible order
factors instead of one: Phi_3(q)=q^2+q+1 and
Phi_6(q)=q^2-q+1. For Phi_3, the construction above with n=3
already supplies a nontrivial positive characteristic-zero
ratio and its local specialization. We need not require its
resultant separately to be nonzero.

For Phi_6 take gamma=2-zeta-zeta^-1 in the full real subfield,
and set

    beta_6 = sigma^3(gamma)*sigma^4(gamma)/(gamma*sigma(gamma)).

In the finite field this equals g^P(q), where
P(z)=z^4+z^3-z-1=(z^6-1)/Phi_6(z). Its order divides both Phi_6(q)
and ord(u), hence Phi_6(q) and m-q^e. In characteristic zero the
numerator and denominator are positive and different. In the
basis 1,zeta,...,zeta^11 modulo Phi_13, the constant coefficient
of their difference is -1 for primitive residues q=2 or 11,
and -3 for q=6 or 7. This is an exact expansion of the four
products and is checked by the accompanying replay.

If F_e shared roots with both Phi_3 and Phi_6, the log modulus
function above would have zeros at 0 and at both 1/2 and 3/2
(the two different 1-Re values of the primitive root pairs).
That contradicts strict concavity in the nonproportional case.
Thus at least one resultant is nonzero. Select that order
factor and use the norm of numerator^D - denominator^D as the
fixed nonzero integer (both arguments are positive unequal).
The full-norm and proportional cases are unchanged. This
completes the theorem for every prime r>=11.
Context for the original prime-r congruence and sufficient
period criteria: [A note on Agrawal conjecture](https://eprint.iacr.org/2009/008.pdf),
Propositions 3.1 and 3.2. The mixed-family extension uses the
prime-power-degree real norm plus the strict-concavity obstruction.
