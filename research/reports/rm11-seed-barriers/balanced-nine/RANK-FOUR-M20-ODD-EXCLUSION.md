# Twenty rank-four defects force even spatial occupancy

In the rank-four, weight-160 profile of Lou–Xu–Wang Open Problem 1
the distance-146 pattern (t,m,w)=(0,20,0) cannot have nonconstant
fiber parity. The even-parity pattern and the separate
(t,m,w)=(2,16,1) pattern remain open. This is an exact
integer replay, not Lean verification.

As the distinguished spatial fiber of u is empty, the common
fiber parity is a linear form ell. If ell is nonzero, every
singular sector has at least two zeros with XOR ell. Here
h0+2h2=16, so h2<=2. The all-flat possibility is already
[excluded](RANK-FOUR-REMAINING-PARITY.md), and a singleton
active sector is impossible at the empty fiber. Thus h2=2
in one active sector, and all six singular sectors have
exactly two zeros and squared spatial energies 56.

Normalize the exceptional sector's low coefficients to +4 at
0 and -4 at p. Its spatial projection is zero modulo three
on p·z=0 and -1 on p·z=1. As in the
[twenty-four-defect screen](RANK-FOUR-TWENTY-FOUR-DEFECT-SCREEN.md),
its integer sum on the second half is 4 and its squared
energy on the first half is 18r, 0<=r<=7. Fixed exact
separators for independent ell and p apply with occupancy
110 and the changed singular energies. The replay checks
every such separator for all ten choices of exceptional
active direction. With ell=p, the same half-energy argument
forces r=0 or 4 and gives the three magnitude profiles of
the exceptional column. The larger +11 pattern is allowed
in the certificate check, although it also fails locally.

Since t=0, every V coset has mean Y=-4 and therefore at least
one low entry. At m=20, at least twelve cosets have the
singleton histogram nine -14, one 2, and six 10. For any
such coset the non-origin spatial projection, up to its
active sign, is chi_d(z)+(3/2)H4(1_S)(z), with |S|=6 and
XOR(S)=ell. It follows that its magnitude must be in
{1,5,7} on odd fibers and {2,4,8,10} on even fibers.
These amplitudes are necessary only on the common
twelve singleton active directions.

The checker enumerates every local u row by its allowed
ternary spectrum, and every choice of v signs on its exact
complement up to global sign. Record which active directions
of v meet the necessary singleton amplitudes. For each
choice of twelve singleton directions, keep only u rows
whose v complement can satisfy all twelve together.
The stabilizer of one fixed exceptional active direction
reduces the 1,820 twelve-sets to 231 representatives.
One integer separator per representative is nonnegative
on all its retained rows and negative on all three
required totals. This gives 693 exact aggregate
contradictions without a numerical solver.

Replay: run `python3 rank-four-m20-odd-exclusion.py`
with NumPy and the adjacent integer certificate file.
