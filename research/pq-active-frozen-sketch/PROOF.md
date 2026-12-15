# Frozen-row active refresh: sharp linear challenge seeds and a specification limit

This is defensive finite algebra. A randomized verifier subroutine is
proved conditional on frozen, authenticated inputs and a faithful
privacy-preserving algebraic opener. It is not active VSS, an
implementation, a new rank-metric hash primitive, or a threshold KEM.

## 1. Active audit model

Let C be an [n,r] Reed–Solomon evaluation code over the finite field F
of size Q, 0<r<n; a valid refresh column is an evaluation of degree
<r and therefore does not alter the stable leading coefficient of a
degree-r sharing. Write H for its full-row-rank parity-check matrix,
l=n-r. Arrange M refresh columns in X. An authenticated non-equivocal
descriptor binds the parent, epoch, roster, coding parameters and an
immutable hiding commitment to the actual rows to be installed,
before any challenge. Distinct contexts and the downstream recipients'
value binding are part of this assumption. A mere signature on one
row or syntax-only commitment is not that interface.

For the fixed-fault version, relative to a valid array X0, up to t
malicious worker rows may be changed arbitrarily before freeze (support
B of size <=t, t<=l). Write E=X-X0 and Z=HX=H_B E_B. Minimum code
distance l+1 implies H_B is injective: a nonzero vector in its kernel
would create a nonzero codeword supported in B. Left inverses show
rank(Z)=rank(E_B), and in fact row span(Z)=row span(E_B). Hence every
row space of dimension at most t is available as a frozen violation,
using that many changed rows. If the whole contributor is authoritative
and maliciously picks arbitrary rows, ranks up to min(l,M) are
available by surjectivity; no claim to identify honest row truth in
that different admission regime. If t<=l, Z=0 means no changes relative
to the valid fixed array, not merely that an arbitrary alternative
was selected.

After freeze only, an ideal public coin chooses an independent
challenge map A:F^M -> F^k, 1<=k<M. Audit accepts iff the sketched
syndrome ZA^T is zero: a separately ideal or proven committed linear
opening reveals faithfully just that value (no raw shares, internal
evaluations, or private commitments leaked) or yields explicit abort.
No successful delivery guarantee against t faulty users is implied.
This is not a proposed homomorphic commitment or secure MPC
implementation; they are possible places to discharge the assumption.
An honest valid array yields zero under any challenge; if the opener
only emits that syndrome, it emits no information about the honest
valid additive contribution beyond the declared metadata. Installation
must separately verify the entire roster/value binding and enforce
one agreed common epoch. Active qualification, timing and erasure
remain separate requirements.

A failure before freeze or a missing committed proof may cause
abort. If a concrete freeze, faithful opening and conditional
post-freeze coin have failure probabilities at most
eps_bind, eps_open, delta_coin (the last conditional TV from target
coin law), overall false acceptance is at most their sum plus the
algebraic collision probability. A fixed real run with multiple
attempts uses an additive union bound, even for adaptively chosen
new frozen inputs, provided each new conditional challenge remains
fresh until its own freeze. These are unconditional run soundness
bounds, not conditional on a resource owner's adversarial abort
selection. Predictable challenge is not covered: any linear map
with k<M has a nonzero kernel before the input is frozen.

## 2. Exact optimum at worst-case Q^(-k) soundness

Define d=M-k. For any random rank-at-most-k linear challenge, suppose
every fixed nonzero input z has Pr[A z=0]<=Q^(-k). Then the min-entropy
of its kernel distribution is at least max(k,d) log_2 Q. Therefore
no arbitrary, possibly nonuniform public seed with less entropy can
generate these challenges. The statement is about the induced kernel,
not about coordinate encodings of the k outputs. The same bound holds
for any reusable random variable subsequently selecting the map
deterministically, since atom probabilities cannot decrease under
taking kernels.

Proof: fix a candidate kernel K of probability p and take a
dimension-d subspace W inside it. For any other possible kernel K',
dim(W intersect K')>=max(0,d-k), by the dimension inequality.
Average the pointwise false-pass bound over all nonzero z in W:
    p + (1-p) (Q^max(0,d-k)-1)/(Q^d-1) <= Q^(-k).
If k>=d, this gives p<=Q^(-k). If k<=d, substitution simplifies
to p<=Q^(-d). This is sharp and does not assume uniform support or
full-rank maps. More generally, with pointwise error epsilon the same
left-hand expression is <=epsilon; in any such scheme worst-case
error is at least (Q^d-1)/(Q^M-1) by averaging over all nonzero
ambient vectors. Uniform d-subspaces attain that last accuracy,
typically at higher seed cost.

Sharp construction: split z=(x,y) with x in F^d and y in F^k;
let E be an extension field of F of degree m=max(k,d), choose a fixed
injective F-linear map iota:F^d->E and surjective pi:E->F^k.
For uniform a in E use
    A_a(x,y) = y - pi(a iota(x)).
It has rank k. For x nonzero, a iota(x) is uniform E, so equality
to y occurs with probability Q^(-k). If x=0 and y nonzero equality
never holds. Distinct a yield distinct maps/kernels: when m=d,
iota is onto so multiplication by a nonzero difference ranges over
all E and pi is not identically zero; when m=k, pi is injective
and any nonzero x distinguishes. This proves exact minimum seed
entropy and an explicit optimal finite family. A nonzero syndrome
matrix contains a nonzero row, giving this same worst-case bound.

## 3. Rank-aware extension

Want Pr[ZA^T=0] <= Q^(-k min(rank Z,rho)) for rho in 1..d,
and syndrome instances of rank rho have unrestricted row space
(e.g. rho<=t<=l in the fixed-worker-error model). In E of degree
m=max(k,d), independently sample rho uniform coefficients a_j and
replace the product map with
    T_a(x)=pi(sum_{j=0}^{rho-1} a_j iota(x)^(Q^j)),
    A_a(x,y)=y-T_a(x).
A row space intersecting the y-axis nontrivially has no chance to
pass. Otherwise projection to x is injective. Take u=min(rank Z,rho)
independent projected points. Their first u Frobenius powers form
a nonsingular Moore matrix over E. Proof: if this square matrix
had a null vector, a nonzero linearized polynomial of degree at
most Q^(u-1) would vanish at u F-independent points and hence on their
whole Q^u-element span, violating the field root bound.
Thus on u ordered projected points the outputs before pi are
jointly uniform, independent even of coefficients numbered u and
higher, and after pi still jointly uniform. Probability of matching
the u desired y values is Q^(-ku); further row equations can only
reduce it. If rank Z>d, pass is impossible by kernel dimension.

When k>=d, this rho*k symbol seed is exact optimal, even against
nonuniform distributions. A candidate kernel contains a rho-subspace,
and that frozen row space has false-pass probability at least the
candidate atom. Thus all atoms at most Q^(-k rho), and construction
achieves this bound (all challenge maps are distinct by Moore
invertibility using rho independent points and pi invertible).
For k<d, construction supplies an upper rho*d but no higher-rank
optimality is claimed; rank-one exact optimum is Section 2.
A stronger bound for arbitrary rho and k<d follows by averaging
uniform rho-subspaces within W in the earlier proof, replacing
the intersection fraction by
    GaussianBinomial(max(0,d-k),rho)/GaussianBinomial(d,rho);
we do not assert optimality of this inequality or of the upper
there.

The balanced or k>=d cases are ordinary rank-metric geometry:
for a uniform family of exactly Q^(k rho) systematic graph maps
T:F^d->F^k, meeting all the rank-rho bounds is equivalent to
rank(T-T')>=d-rho+1 for distinct pairs. Indeed maps with identical
restriction to a rho-subspace would collide on that same graph
row space, exceeding the bound. Conversely every restriction to a
rho-subspace occurs once when the pairwise condition holds, since
there are exactly Q^(k rho) possible restrictions. Lower rank
restriction counts follow by extending bases. This is the familiar
MRD structure, not a new code or primitive.

Concrete field-payload example Q=256, M=64, r=12, n=64, t=4:
* k=16 and worst-case rank-one soundness 2^-128 needs exactly
  384 seed bits, versus 8192 for a fully independent 16-by-64 map.
* k=32 with rho=4 needs exactly 1024 seed bits versus 16,384 for a
  fully independent 32-by-64 matrix, preserving its bound
  2^(-256 rank Z) for all actual ranks 1..4. If 32-output maps only
  need rank-one worst-case, the exact seed is 256 bits.
These are costs for the authenticated mathematical challenge only.
The opener, agreement, field arithmetic, and verification may dominate;
we do not assert whole-protocol throughput or public transcript bytes.

## 4. "Actual honest rows are consistent" is not a realizable decision

Independently, an active protocol cannot be specified to accept iff
the actual hidden honest set's rows extend to C despite any t Byzantine
workers, with reliable private links and authentication, when t>=1
and n>r. Let the same nominal input vector have one nonzero entry.
In one admissible world corrupt only that entry's worker and have
it execute the honest algorithm on its nominal row; then all honest
rows extend to the zero codeword. In another world all workers
are honest and use the same nominal inputs, which cannot extend
to any codeword by minimum distance >=2. Honest and Byzantine
processes can be coupled with the same tapes and message schedules;
public outputs have identical distributions. Therefore accept-error
and reject-error sum to at least one for this specification.
Even if the system is told exactly t workers are corrupt, choose
two t-sets, one containing and one excluding the bad entry, and
take n-t>r; the same proof works. For exactly t and n-t<=r the
predicate is vacuous because any honest restriction extends.
This does not contradict VSS: the latter protects qualified,
committed values and requires honest-dealer correctness under
appropriately stated adversarial conditions, not truth about the
unmarked honest partition. Reliable origin authentication alone
does not certify a worker's semantic honesty or the installed value.

## 5. Primary provenance and exact replay

* Carter–Wegman universal hashing, 1979,
  https://doi.org/10.1016/0022-0000(79)90044-8. Hayashi–Tsurumaru
  https://arxiv.org/pdf/1311.5322 Section V-A already contains a
  closely related binary extension-field family when d=k;
  their dual-universal alternatives impose other goals. Freivalds
  randomized matrix verification supplies the standard independent
  sketch baseline. Gabidulin 1985
  https://www.mathnet.ru/eng/ppi967 supplies classical maximum
  rank distance constructions. These do not justify a claim of
  first such hash or code; the application here singles out the
  conditional active freeze/open contract and matching seed floor.
* HJKY https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF and
  GoSSamer https://opencryptology.org/2025/1516 address actual
  proactive qualification and degree checks, including stronger
  active and asynchronous models. This is not a comparison to their
  end-to-end security, communication, or runtime. FIPS 203
  https://csrc.nist.gov/pubs/fips/203/final standardizes computational
  ML-KEM, not these authenticated/hiding share checks. NIST IR
  8214C https://csrc.nist.gov/pubs/ir/8214/c/final distinguishes
  threshold operations with matching underlying functionality; no
  threshold ML-KEM or active post-quantum construction is claimed.

Run python3 check.py and pinned Lean 4.27.0 BoundSketch.lean.
Python checks extension-field multiplication, rank-1/2 sketch
probabilities, kernel capacity, exact rational intersection identity
and four RS honest-partition examples. Lean verifies only the
selected seed/bit fixture, not the main probability or composition.
