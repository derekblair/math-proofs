# Interleaved forced-location fingerprint sketches (fixed faults only)

This is an exact coding result in the opaque, same-target, fixed-fault model of
`derekblair/math-proofs` PR #141. It is not a new KEM, an adaptive-fault result,
a post-sketch entropy claim, or a recommendation to deploy. The fingerprints
are ideal calls, not ciphertext-authentication proofs. Original prior art:
Schmidt, Sidorenko and Bossert, [Collaborative Decoding of Interleaved
Reed–Solomon Codes and Concatenated Code Designs](https://arxiv.org/abs/cs/0610074)
and [A Multisequence Shift-Register Synthesis Algorithm](https://arxiv.org/abs/cs/0702130).
In particular, multisequence recurrence decoding and the standard subspace
failure argument are prior art. Our scoped contribution is the concrete
mixed-length forced-root sketch and its exact matching budget in the specified
architecture and fixed comparison, not priority for those general ideas.

## Model and accounting

There are 64 distinct record addresses, 8 fixed erased addresses, and 56
selected private component reads. The genuine shares are evaluations of one
polynomial of degree <44 over F=GF(2^256), at 64 distinct points. Up to 12
selected reads return wrong values, at fixed addresses. This finite-field
coding layer leaves the predecessor's f=4 and pre-sketch rank 40 unchanged;
it makes no affine-rank/entropy claim conditioned on this new sketch.

The sender uses one local ideal fingerprint query per address on a distinct,
domain-separated (address, genuine value) input. The receiver uses one local
ideal fingerprint query per selected address on its returned value. The
\(k\le12\) wrong inputs are fixed independently of the fingerprint oracle,
and are distinct from the sender's inputs and from each other by
address/domain separation. Thus conditioned on genuine fingerprints the
wrong fingerprints are independently uniform. The bound is an
honest/genuine-unchanged-body fixed-fault availability claim; the exact
no-wrong-reconstruction proof below holds for every mismatch matrix, not
just uniform ones. Final acceptance uses the predecessor's one separate
confirmation call, for at most 57 ideal reads in all; it need not always be
performed on reject. No selected private component read is saved.

Let G=GF(2)[X]/(X^6+X+1); fix 64 distinct points \(\alpha_i\in G\) and 22 ordered
fingerprint lanes, each a six-bit G symbol (132 fingerprint bits per address).
Fix \(u_l=1\) in 11 lanes and \(u_l=2\) in 11 lanes. If genuine symbols
are \(z_{l,i}\), sender sends the moments
\[
 S_{l,j}=\sum_i z_{l,i}\alpha_i^j,\quad 0\le j<8+12+u_l.
\]
Order first by lane, then moment; encode each field element in its six-bit
polynomial basis and pad the resulting 2838 bits with two zero bits to 355
bytes. This adds +355 bytes to the unchanged 70,272-byte payload or +334
bytes relative to the 70,293-byte legacy baseline with a 21-byte tag;
total is 70,627. Compare +511 relative to the *same* 70,293-byte baseline
for the earlier full polynomial sketch (532 bytes), and +366 absolute over
70,272 for the prior 366-byte short exhaustive sketch: respectively 177
and 11 fewer transmitted bytes (70,804 and 70,638). These are exact matched
format counts, not a general bound for all formats. See [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
for the standard ML-KEM sizes used by the predecessor's payload accounting,
not for security of the combined scheme.

## Decoder

Write A for the eight erased locations and E for the k actual erroneous
returned shares, even if some have matching fingerprint. Subtract each
receiver's moment sum over nonerased positions from the sender's moment.
Multiply/window-combine the result with the coefficients of
\(g_A(X)=\prod_{i\in A}(X-\alpha_i)\): if the raw deviations are
\(\Delta_j\) and \(g_A(X)=\sum_s g_sX^s\), set
\(D_j=\sum_sg_s\Delta_{j+s}\). This gives exactly
\(
D_{l,j}=\sum_{i\in E}d_{l,i}\alpha_i^j
\)
for \(0\le j<12+u_l\), where \(d_{l,i}=g_A(\alpha_i)(z_{l,i}-z'_{l,i})\).
The factor is nonzero outside A. Build one row per lane and shift
\(0\le j<u_l\), with columns \(s=0,\ldots,12\) given by
\(D_{l,j+s}\). Let V be the kernel in G[X] of degree at most 12. Drop
precisely the non-erased locations where every polynomial in V vanishes,
checking this on a row-reduced basis. From the fixed first 44 surviving
addresses interpolate the F-share polynomial, test consistency against
*all* surviving returned shares, and reject on any mismatch. Then apply
the distinct inherited confirmation gate; no polynomial or progress
diagnostics are released on failure.

The actual locator \(\prod_{i\in E}(X-\alpha_i)\) belongs to V whether
or not there are collisions. Consequently no healthy location is removed.
At least 44 healthy locations always survive. Thus any interpolant accepted
by the all-survivors gate agrees with the genuine degree-<44 polynomial
on at least 44 points and is exactly genuine. If even one wrong share
survives, that consistency gate necessarily rejects. This guarantee assumes
the genuine body/sketch, not a universally adversarial sketch.

Evaluation on E maps degree-≤12 polynomials surjectively onto G^k by
interpolation. On these evaluations the recurrence system is exactly
\(M v=0\), with row (l,j), column i entry \(d_{l,i}\alpha_i^j\).
Therefore all actual errors are forced roots iff \(\ker M=0\), including
the \(k=0\) empty case. Failure of this rank condition is *exactly* the
consistency rejection event for genuine unchanged input, before the final
confirmation gate. Polynomial operations, one 33-by-13 elimination, root
checks of a basis, and one F interpolation replace subset enumeration.

## Exact probability and fixed architecture budget

For a projective candidate vector on E with h nonzero coordinates, the
conditions from lane l have rank min(h, u_l) in that lane's independent
uniform mismatch column variables: diagonal multiplication by the nonzero
candidate coordinates preserves the rank of a Vandermonde block.
There are binomial(k,h)(Q−1)^(h−1) projective candidates, Q=64.
The union bound increases with k, so for k≤12 it is at most
\[
 12/64^{22}+74,958,198,140,788,019,253/64^{33}
 <0.814\,2^{-128}.
\]
The numerator is the exact sum over h=2,...,12. Randomness here is inherited
only from the ideal fingerprint after fixing all addresses and returned
wrong values. This is not an adaptive caller bound.

For comparison, retain exactly the G×22 lane architecture, moment lengths
8+12+u_l, and the all-kernel forced-root rule just specified. If any lane
is inactive (u_l=0), fixing just one erroneous address yields an all-active
collision probability at least 64^-21>2^-128 and failure. Otherwise suppose
U=sum_l u_l≤32. Increasing lengths only helps, so pad to U=32 while keeping
all u_l positive, and thus u_l≤11<12. Fix k=12. There are
M=63^11 all-nonzero projective candidates and each kernel event has
probability 64^-32. For distinct candidates, each lane has joint rank at
least u_l+1. Indeed, their row spaces are coordinatewise rescalings of
degree-<u_l evaluation codes on E. If equal, a diagonal multiplier
preserves that code. For each prescribed u_l−1 distinct zeros the
subcode is one-dimensional and nonzero on every other position, so the
multiplier is constant off those prescribed zeros. Choose such zeros
avoiding any two given positions (u_l−1≤10), proving it is scalar and
contradicting distinct projective candidates. Lane independence makes the
pair intersection probability at most 64^-54. Bonferroni then gives
\[
 M/64^{32}-{M\choose2}/64^{54}>2^{-128}.
\]
Consequently at least 33 extra recurrence rows are needed in this
particular fixed architecture. This is not a lower bound for another
field, a different sketch encoder, other lane counts, a different decoder,
or a secure KEM.

## Conditional inherited confidentiality statement

Not a new QROM reduction. The predecessor's fake-prefix confidentiality
transfer may be reused only if its independently secure component,
domain-separated ideal-oracle, hidden affine-input, fake-prefix and
no-observable-intermediate-trace assumptions are preserved. Rebuild the
new public sketch from the *same complete fake-prefix fingerprint vector*
in the coupled fake game; it is deterministic postprocessing of that
vector. Receiver local addresses remain the same 56 affine candidate inputs,
and one final confirmation address remains; abstract work/query and gate
accounting must treat elimination, forced indices, diagnostics, and timing
as non-observable. This note does not establish those assumptions, any
actual API leakage model, permitted adaptive-fault/progress transfer, or
security of real ML-KEM variants. No new confidentiality number is claimed.

## Controls

`forced_lane.py` is fresh exact reconstruction/checker, not recovered
original bytes. Its two toy fields exhaust 1601 and 772 mismatch fixtures
respectively (second across every possible fixed single erasure), independently
enumerating all polynomial coefficients and using Horner evaluation for
the forced-locations witness, and checking the all-survivors rule. It also
tests 702 distinct projective pair controls and actual 64/8/12 full-size
positive and noncollision rank-two rejection fixtures, plus exact rational
bounds and byte counts. No Lean verification is claimed.
