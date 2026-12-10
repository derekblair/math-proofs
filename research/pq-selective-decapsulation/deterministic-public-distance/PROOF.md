# Sharp deterministic public sketch for arbitrary bounded returns

This is an information-theoretic, one-way sketch theorem for an abstract
opaque service. It is not a confidentiality-preserving replacement for PR
#141, a deployment recipe, or a new KEM. Polynomial evaluation codes and
their distance bound are classical: see
[Reed and Solomon, 1960](https://doi.org/10.1137/0108018).
The point here is the exact matched wire/private-read/ambiguity boundary
when switching the same fixture from fixed oracle-independent faults to
zero-error availability for arbitrary bounded faults.

## Model

Let F be a finite field of size q, with n distinct original evaluation
points. The target is an arbitrary polynomial P of degree <t. Receiver
gets its evaluations at m selected coordinates, with up to e replaced
by arbitrary field values; unused coordinates are erasures. Positions and
values may depend on the true polynomial, public sketch, previous
returns and all local randomness. The receiver has a genuine/authenticated
public sketch, knows the selected coordinates, and is to recover the
polynomial with zero failure for every admissible vector. There is no
receiver-only target-correlated side information, target-dependent
confirmation oracle, other protected advice, or second sender round in
this coding recovery core. Any pre-existing independent coins can be
fixed for zero error. A public target-dependent tag used to disambiguate
must be counted in the total sketch. All other public metadata in this
abstraction is fixed independently of P. In particular the rest of an
actual cryptographic wire is NOT asserted to carry no extra information;
the lower bound is for the stated sketch-only abstraction.

Write r=t+2e-m and assume 0<=m-2e<t and q>=n+r. The matched
parameters are n=64, m=56, t=44, e=12, r=12, q=2^256.

## Lower bound, including nonlinear encoders

Fix any selected set and fix the polynomial values at any m-2e of those
points. The number of remaining degree-<t polynomials is q^r (independent
evaluation constraints). Their selected words differ at at most 2e
coordinates. For any two different polynomials, split their differing
coordinates into two sets of size <=e; a word that uses one codeword's
values on the first set and the other's values on the second is at
distance <=e from both. Their sketches therefore cannot coincide, since
that one transcript would force two different outputs. Pigeonhole gives
at least q^r sketch messages even for a nonlinear scheme. In a fixed
wire format this is r log2(q) bits, 3072 bits or 384 bytes here.
The argument also applies to a randomized encoder with zero-error
no-reject correctness if one fixes independent public randomness and
uses disjoint possible sketch supports on each pair. It does not prove
a bounded-error lower bound, an interactive/secret-sender-state or
receiver-private advice lower bound, or a lower bound with a separate
oracle giving target-dependent answers.

## Upper bound and exact receiver

Sender transmits r genuine evaluations at distinct *virtual* points
outside all n original points. Applying the sketch readout to any set of
m selected positions gives m+r=t+2e distinct coordinates. Two different
degree-<t polynomials then differ in at least 2e+1 places, so there is a
unique closest word within distance e when additionally requiring exact
agreement on virtual values.

For a direct polynomial-time check, let y_i be the received vector
concatenated with the uncorrupted virtual values, at distinct points a_i.
Solve the linear equations Q(a_i)=y_i E(a_i), with monic degree-e E and
degree(Q)<t+e (so e+t+e unknown coefficients). A solution exists for an
admissible vector: multiply the true error-locator polynomial by the
appropriate power of X to fill degree e and let Q=P E. For any solution,
Q-P E has degree <t+e and vanishes at the >=(t+2e)-e=t+e honest
coordinates, so it is identically zero. Divide by E, reject unless the
quotient has degree <t, matches all virtual values, and has at most e
discrepancies among actual selected responses. In the promised model the
decoder always recovers the correct polynomial deterministically, no
matter how the responses were generated. This is a final-vector claim,
not a side-channel/transcript claim or a beyond-budget guarantee. At
e+1 errors a wrong polynomial can in fact be within radius e for the
same sketch, as the exact synthetic control demonstrates.

The sketch-only core uses 56 private component reads and **zero** local
fingerprint or confirmation calls, not fewer private component reads.
If a logically separate existing final gate is retained, count its
one call separately and honor its own acceptance assumptions; the
information-theoretic recovery is already complete without that gate.
No other cryptographic primitive is replaced by the distance calculation.

## Privacy and accounting

Twenty-four errors of pairwise distance is precisely the overlap
threshold; consequently in *any* deterministic public sketch fiber,
projection onto any m-2e selected coordinates is injective. A uniform
target conditioned on a public sketch fiber can have at most q^(m-2e)
possible values (at most 8192 bits of log support here, versus 11264
unconditioned). For the explicit virtual-point sketch each fiber has
exactly q^(t-r)=q^32. If f=4 existing revealed values are at distinct
points from the virtual points, as when they are original share
evaluations, they impose four further independent conditions in this
construction. On a uniform polynomial the exact remaining affine rank
is 28, not 40. More generally, the same q^(32-4) upper bound on support
holds for every sketch if the four revealed values are among the 56
selected coordinates: include their positions among the 32-coordinate
injective projection. For arbitrary auxiliary side information, or for
revealed coordinates all outside the selected set and a different sketch,
do not infer that four more dimensions must necessarily be lost.
These are conditioned polynomial-ambiguity statements, not a claim
about a real key's entropy or any QROM experiment.

Using PR #141's 70,272-byte unchanged payload length for raw comparison,
384 adds to 70,656, +363 over the 70,293-byte legacy reference, and 29
more than the 355-byte sketch's 70,627. These are sketch-only comparisons
where any independent confirmation field is counted using the same
convention for both; adding new authentication bytes increases the
totals. The original 355-byte sketch retains its own oracle-independent
fixed-fault rejection bound and its conditional confidentiality discussion.
Here *genuine sketch* is an explicit premise. A way to provide it, and
any privacy-preserving authenticated transport of the 12 evaluations,
would need separate service/API or primitive assumptions. In particular
this is not an unconditional complete replacement preserving secrecy:
there is a sharp zero-error versus public polynomial ambiguity
trade-off in this one-round sketch model.

## Exact controls

Run python3 check.py. GF4 control exhausts every small public sketch and
received transcript and compares with brute-force radius candidates,
including no-solution cases. Full 64/8/12 geometry is checked in the
synthetic field of 256 elements, not GF(2^256); trial counts cover all
error weights 0–12 twice, and include both a beyond-budget rejection and
the coding distance sharpness fixture. The general-field validity is the
proof above, not extrapolation of those small-field controls. No Lean
verification or real service test is claimed.
