# Timed envelopes resilient to exceptional credential leakage and outages

## Scope and game

A designated trusted publisher authenticates one immutable envelope per job.
A trusted enrollment authority generates independent recipient KEM keypairs,
publishes authenticated public keys, and installs each private key into a
same-state recipient/cohort on its one contiguous closed integer lifetime.
It is erased outside that lifetime except for the explicitly budgeted
disclosures. No retained master seed, plain-text or session-key cache,
derived secret capabilities, rollback, or other effective disjoint
decryption input is available. Copies kept by a compromised enrollment
authority are not included in any guarantee beyond explicit key disclosures.
Public header context and time are not private.

Job j has a required pointwise availability window A=[a,b] inside a secrecy
guard G=[L,R]. At each t∈A, recovery must work after removal of any f
currently live credentials at that tick (fail-stop local outages, not
Byzantine replacement). Correctness uses only remaining state and the same
public information as an observer. A fixed challenge job exposes its signed
envelope and a candidate session key, real or independent uniform. The
observer adaptively pools arbitrary full recipient credential snapshots
outside G and additionally asks an exceptional leak oracle for the private
keys of at most b_leak distinct credentials (it may select keys that are
otherwise safe, e.g. a residual copy or independent escrow leak).
Exceptional disclosures are single key identities, not arbitrarily broad
snapshots, copied application plaintext, or authority state leaks.
The observer may query other ordinary issuance and try chosen envelopes
in the authenticated nonchallenge decapsulation interface. It may not
take a full in-guard snapshot or obtain the challenge through legitimate
authorized read during A. As in authenticated KEM IND games, exact
challenge envelope decapsulation is inadmissible at any date. If a caller
is allowed to obtain and copy the target decryption, encryption cannot
provide revocation of that copy. No network, deployment, HSM or physical
erasure implementation is proposed.

Write r=b_leak+f+1 and t0=b_leak+1. Credential registrations and independent
KEM wrapper invocations are the resource units. Independence is per
credential version, including distinct credentials with identical time
lifetimes. A wrapper identity references its enrolled credential and cannot
implicitly address extra keys. Random KEM/shared-key failures are neglected
in the exact combinatorics and charged in the conditional reduction.

## Theorem 1: exact multicover criterion

A credential is safe for j if its entire lifetime lies inside G. A feasible
selected set of wrapped credentials must have at least r distinct safe
credentials live at every t∈A. If some point has at most b_leak+f such
keys, schedule a legal f-outage pattern hiding all but at most b_leak of
them from the honest recipient at that point. Probe L−1 and R+1: each
unsafe credential live at t is included in at least one of those
out-of-guard snapshots by contiguity. Use the exceptional query budget
on every remaining safe credential live at t. The pooled observer now
knows the entire set of remaining wrapped credentials needed to run
legitimate recovery at that point; correctness alone contradicts secrecy.
The argument grants the simulated recipient full knowledge of outage
metadata and uses no monotonicity assumption on the recovery combiner.
The adversary needs no actual control of outages: worst-case correctness
means it may emulate the authorized receiver on its chosen reduced state.

Conversely suppose a chosen multiset of intervals has safe coverage
multiplicity at least r on A. It decomposes into r pairwise disjoint
labeled covers of A. Proof: consider the finite 0/1 tick-by-credential
matrix M (collapse adjacent identical rows if useful). Each column has
consecutive ones. It is totally unimodular, as is the system with M,
−M and identity constraints. To pick the first color, impose
0≤x≤1 and 1≤Mx≤M1−(r−1)1. Fractional x=1/r is feasible since
d/r≤d−r+1 at each original degree d≥r. This bounded integral polytope
has a 0/1 vertex. Remove that integral cover and repeat on the
remaining (r−1)-fold cover. All wrapped credentials can be assigned
a color at the end; no key is shared between colors of one object.
Colors may differ per job, since all color bindings are authenticated
in the header. Taking a minimum r-fold interval cover is also an
integer LP with the same consecutive-ones matrix, so polynomial in
the compressed matrix size; this is not a hardness result for
finding an optimal registry across arbitrary windows.

Choose a degree-(t0−1) random polynomial over GF(2^κ), with uniform
constant term K. One distinct nonzero evaluation point per color
requires r<2^κ. For each credential in that color mint a fresh
(C_i,P_i) KEM encapsulation and send (C_i,P_i XOR corresponding share).
Any one live credential per color supplies its share. At any t an
outage of f credentials destroys at most f colors completely. At
least r−f=t0 colors remain, so interpolate K. At b_leak exceptions
the attacker opens keys in at most b_leak colors; ordinary outside
snapshots reveal none of the selected safe credentials.

## Conditional adaptive secrecy

The publisher signature covers canonical full bytes including publisher
domain, object ID, operation purpose, cohort, time windows, ordered
color points, key versions, wrappers and any bound payload bytes.
Honest issuance never signs arbitrarily supplied wrapper bytes.
Require strong chosen-message unforgeability and single-key IND-CPA KEM
security against QPT with classical oracle input/output. First replace the
nonchallenge decapsulation oracle by the exact signed issue table: reject
invalid/off-table envelopes and return ordinary eligible outputs for
unchanged honest envelopes. An off-table valid message/signature pair
gives a strong forgery, including an alternate signature on previously
issued bytes. Differences on valid envelopes are bounded by the
total honest KEM wrap decapsulation error. This gives overhead
2ε_sSUF+2ε_corr when comparing both candidate worlds. There is no
malicious-sender oracle or ordinary public IND-CCA claim.

Let J be the count of target wrappers. Partition accepted transcripts
by the lexicographically first f+1 colors never exceptionally disclosed;
there are always at least f+1. For each fixed color set S, consider
the contribution of its event (not a conditional probability):
stop with event false at any attempted opening of an S color
credential, including prechallenge. This preserves that event by
monotonicity. Replace the wrapping pad for each credential of the
colors in S by independent uniform, one challenger each using the
honestly scheduled public key. Other encapsulations under the same
key are public and their secrets known to the simulator. Do this in
both real and uniform-candidate worlds. In the resulting distributions,
all S masks hide their shares perfectly; at most r−(f+1)=b_leak
other shares exist. Shamir privacy makes the constant term independent
even of all those shares, so it is independent of the complete simulated
view and the event test. The real and fake event probabilities coincide.
Sum the changes; every component lies in exactly binom(r−1,f)
size-(f+1) sets, so the concrete distinguishing gap is at most

     2 binom(r−1,f) J ε_KEM + 2 ε_sSUF + 2 ε_corr.

The reduction is linear in wrappers when f=0, and polynomial in r
for fixed small f. It is not a tight claim for large f. The challenge
registry, job and color schedule are fixed in the one-target loss
claim; any predeclared finite menu of target templates can instead
charge the sum of their KEM terms by standard transcript event partition.
This is conditional authenticated private-sender KEM security against
specified bounded leaks, not a new primitive or justification for
handling unrestricted erasure failure.

## Theorem 2: exact grid frontier with leakage and outages

Take n² jobs, A=G=[L_i,R_j], L_1<...<L_n<R_1<...<R_n.
The least possible enrollment is r(2n−1). At any enrollment cap
m≥r(2n−1), the least possible total wraps without peak restriction is

    W(m) = 2r n² − min(m,r n²).

To prove enrollment necessity, for every left endpoint L_i, job (i,1)
requires r safe keys live there, and their lifetime must start exactly
L_i and end at most R_1. Likewise for each right endpoint R_j,
job (n,j) requires r keys whose end is R_j and whose start is at
least L_n. Select exactly r witnesses per such constraint. Left
constraints are disjoint from each other, as are right. The only
possible shared witnesses between one left and one right group are
at (L_n,R_1), which share at most r. This gives the lower bound.
For any job select r covered keys at each endpoint. Their overlap
consists only of exact-lifetime keys [L_i,R_j], so if there are a_ij
such keys in the registry, that job needs ≥2r−min(r,a_ij) wrappers.
Sum across jobs and use Σ min(r,a_ij)≤min(m,r n²).
 
For attainment enroll r copies of each of the 2n−1 original
boundary keys [L_i,R_1] and [L_n,R_j], counting the common group
once. Supplement with any desired exact copies for interior jobs,
up to r per exact window. At each interior job use one color per
exact copy and fill the other colors by disjoint two-interval
covers from its left/right boundary copies. Each boundary job uses
its r exact singleton colors. This attains all enrollment and
wrapper bounds. Individual ciphertext-component bytes have not
been proved minimal among algebraic KEMs or other encryption.

The least feasible peak is r. Under that exact peak, the least total
is r n³, with minimum enrollment as well: all ticks of the outer
job need r keys, so its entire operational period has exactly r
live keys. At each job start L_i (resp. end R_j) all r keys then
live must start there (resp. end there), because an exact-window
job needs r safe keys. Thus all r residencies split at every
atomic cut L_i or R_j+1. Every job needs at least r(n−i+j)
wrappers, throughout or when a timeline is split further. The
r-fold replicated atomic schedule attains the sum.

At an enrollment cap r(2n−1)≤m≤r n², equality at the unrestricted
peak wire optimum requires Σ min(r,a_ij)=m. Hence all m keys
used to attain the exact count must have exact job lifetimes
(with no >r redundancy), and all those intervals coexist on the
common core [L_n,R_1]. The minimum peak attaining W(m) is exactly m.
For intermediate peak p only general lower/upper controls are
given: W≥2r n²−min(m,p,r n²) by the common core, and for p∈[r,2r]
one may mix p−r independent peak-two base registries with 
2r−p independent peak-one registries using the same total
r(2n−1) credentials and sum the wrap counts. Each layer's
coverage remains one color. We do not claim that upper is optimal.

## Raw bytes and limits

Compare exact-window no-branch-switching baseline (r independent
exact keys per job, the same outage/leak tolerances). In the present
independent-wrapper model r n² registrations and r n² wrappers
is exact for that baseline. With b_leak=f=1, r=3, n=32, optimized
timed switching moves from 3,072 to 189 registrations and from
3,072 to 5,955 wrappers (or 98,304 at minimal peak 3).
Using hashed-directory identities and signatures identically in both
models, raw FIPS 203 ML-KEM-768 counts alone are 1,184 public bytes
and 2,400 encoded secret bytes per key, plus 1,088 ciphertext bytes
and 32 share-mask bytes per wrapped component. This saves
3,413,472 public bytes and 6,919,200 encoded private installation
bytes per recipient at the cost of 3,228,960 additional raw
component traffic bytes per corpus, holding signatures/headers
and payload out. Simultaneously live encoded secrets move from
7,372,800 bytes baseline to 453,600 bytes for wire-optimal
switching, or 7,200 at the atomic extreme. There is no measured
benchmark and other seed formats can change physical byte totals.

The model still requires secret future provisioning outside an
earlier receiver snapshot boundary; encrypted staging readable
from the snapshot is not sufficient. Unbounded residual disclosure
breaks the premise. Neither this model nor the baseline implements
Byzantine share correction, protected hardware, cache erasure,
recovery of past exposed session keys, or access revocation for
an agent legitimately given the target output.

## Primary comparators

* [Fulkerson–Gross](https://msp.org/pjm/1965/15-3/pjm-v15-n3-s.pdf)
  (consecutive-ones/TU), [Bollobás et al.](https://people.maths.ox.ac.uk/~scott/Papers/coveringsjournal.pdf)
  (polychromatic/cover decomposition), and [Shamir](https://doi.org/10.1145/359168.359176)
  (threshold sharing): these mathematical tools are prior.
* [RFC 9629](https://www.rfc-editor.org/rfc/rfc9629.html) and
  [RFC 9936](https://www.rfc-editor.org/rfc/rfc9936.html) wrap one CEK
  for multiple OR recipients; a single leak of one authorized
  full-CEK wrapper is outside a bounded-leak threshold guarantee.
  No claim of CMS conformance for the proposed schedule.
* [Green–Miers](https://isi.jhu.edu/~mgreen/forward_sec.pdf) punctures
  a changing decryption state, outside contiguous independent locks.
  [Dynamic threshold KEM](https://eprint.iacr.org/2024/1311) has different
  decentralized setup/verification/assumptions and does not provide a
  comparable byte baseline for interval-local recipient state.
* [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) size source;
  [KEM Combiners](https://eprint.iacr.org/2018/024) explains the need
  to distinguish signed trusted-publisher applications from public CCA.

Priority for this exact leak/outage timing frontier is unverified.
No novelty or security-strength claim is made for ML-KEM, signatures,
Shamir sharing, or interval-cover decomposition. General theorems are
written; Lean and Python validate stated arithmetic and finite controls.
