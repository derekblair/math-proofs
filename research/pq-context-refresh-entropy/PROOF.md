# Sharp refresh entropy for bounded authorized context-key tests

## Exact ideal game

Fix field F of size Q, n>=f+1 workers with distinct nonzero locators,
f>=1, E>=2 epochs, and M pairwise distinct typed context handles. Context
handles are independent of the secret random choices; a stable handle
continues to name the same context across state epochs. The authorization
system is treated as an independently enforced ideal gate. Approved Open
returns only the corresponding legitimate stable key, not underlying
partial values, randomness, or stale rows. Repeated opens and Test of
already opened contexts are excluded by the experiment. The total
cumulative budget is at most o distinct other opens and h distinct Test
contexts (h>=1, M>=o+h). These budgets are not reset at refresh. Can
interleave with captures and epoch advancement, including after Test.
Each epoch exposes full current snapshots of at most f distinct workers
(one field evaluation for each context per worker). The experiment does
not reveal refresh deltas or stale copies, and assumes whole-epoch
agreement, correct participants, healed channels and effective erasure
for anything not in the modeled observations. No physical mechanism
is proved for these assumptions.

Initial stable key vector K is independent uniform in F^M. For each
context tau, P_{0,tau} has degree at most f with leading coefficient
K_tau and independent uniform lower coefficients. Subsequent states
add R_{j,tau} of degree <f, preserving each context's leading coefficient.
The entire array R of refresh coefficients in all contexts and
boundaries may have any joint law, but it is sampled independently of
the initial lower coefficients and K, equivalently independently of
the whole initial polynomial array. For a public setup descriptor D
the independence and uniformity are required conditional on each
supported D; refresh law may depend on D. This is not a theorem for
state-dependent, correlated-initial or input-dependent refresh, nor
does it count entropy conditional on the eventual leaked transcript.

In Real each distinct permitted Test(tau) returns K_tau; in Fake it
returns independent uniform F values. These replies are classical.
An observer can compute quantumly on classical observations but has
no coherent access to private registers, oracle transcripts, or
ciphertexts/confirmation artifacts depending on the true key. This
is a threshold-key release game, not IND-CCA, public-key encryption,
or an ML-KEM threshold decapsulation reduction. Ideal internal
interpolation from any f+1 legitimate **same-epoch** shares yields
an approved key without emerging side data. Canonical context matching,
fresh authentication, wrong-key suppression, the enforcement of budget,
and fine-grained authorization are independent interface assumptions.
Test is an experiment, not permission to open an unauthorized key.

## Exact lower bound

Set s=o+h. Even to meet perfect real/fake equality on all **fixed**
permitted capture schedules and fixed disjoint Open/Test sets,
    H(R | D) >= (E-1) f s log_2 Q.
Here H denotes Shannon entropy. The bound assumes no other hidden
auxiliary mechanism changes the additive refresh state.

Fix D. A batch of exactly f observed rows in epoch j defines a unique
interpolant I_j of degree <f. Write A_j(X)=prod_{x in F_j}(X-x) for
the monic root polynomial of the capture locator set. Then the full
state polynomial vector is exactly
    P_j = I_j + A_j K,
so from observations the adversary knows
    Y_j = I_{j+1}-I_j = R_j - (A_{j+1}-A_j) K.
Conversely capture rows are deterministic in (I_0,Y_j) for given
schedule. I_0 is independent uniform regardless of K and R because
the initial lower coefficient map onto f evaluations is an affine
bijection for each fixed leading coefficient K.

Fix f locators F_0 and any extra locator y. For each i in F_0 replace
i with y, giving F_i'. The root-polynomial differences
    D_i = A_{F_i'}-A_{F_0}
have degree <f. At any locator in F_0 except i both terms vanish,
and at i precisely A_{F_i'} is nonzero. Thus D_i form a basis of
degree-<f polynomials by independent evaluations on F_0.

Represent each R_j in that basis, with coefficient blocks R_{j,i}
in F^M. For any chosen block (j,i), take the fixed schedule with
capture set F_0 for all epochs through j and F_i' for all later
epochs. All other boundary differences are zero, and the only
nonzero difference there is D_i. Hence the public-to-observer
capture data determine all other coefficient blocks R_- and the
remaining vector Y=R_{j,i}-K. Conversely this data plus independent
I_0 is the full capture data. Given any R, uniform K makes Y uniform
independent of R. Conditioning additionally on K_O for any opened
labels O fixes R_{j,i} at precisely those coordinates using Y.
Perfect privacy of tested K_T conditional on full captures and
authorized openings therefore implies that the T projection of
R_{j,i} is uniform conditional on (R_-, projection onto O), for
all disjoint |O|<=o, |T|<=h.

Any set of s labels has first o coordinates jointly uniform
conditional on R_- by the chain rule and the allowed smaller
single Test after each subset of previous coordinates. Apply the
joint h-Test premise to the final h conditioned on the first o.
Therefore every s-coordinate projection is uniform conditional
on all other coefficient blocks. In particular
    H(R_{j,i} | R_-, D) >= s log_2 Q.
Sum these inequalities over the (E-1)f blocks: the ordered entropy
chain rule conditions on only preceding blocks, which can only
increase each term. This proves the claimed lower bound for arbitrary
nonuniform correlations across epochs and labels. No linearity
assumption on the law of R was used.

At equality, rotate the entropy-chain ordering to put any chosen
block first. Equality in all conditional-entropy inequalities forces
each block independent of the other blocks (given D); each block
has entropy s log_2 Q and uniform s-projections. Thus any such
projection determines its whole block, which is uniform on a
size-Q^s support (index-one orthogonal array). This is a necessary
structural condition relative to the displayed basis, not a claim
that every nonlinear array suffices under every schedule.
In the all-other-open single-target case s=M each block must be
exactly uniform over F^M, and the entire coefficient array is
independent uniform in its standard coefficient basis as well.
For this case secrecy for every differing target key after fixing
the other keys permits no sharing of refresh entropy at all.

## Achievability even for adaptive actions and Tests

Assume a linear length-M MDS evaluation subspace L of dimension s
over F, for example evaluations of degree <s at M distinct field
elements when M<=Q. Use independent uniform vectors in L as the
f coefficient blocks at each boundary, sampled in any fixed basis
of degree-<f polynomials. Since L is linear, this makes each boundary
uniform on L-valued polynomials of degree <f regardless of the basis.
Entropy is exactly the lower bound. The lower bound itself has no
M<=Q restriction (attainment may require other structures when it fails).

For any specified complete classical observation history, let F_j
be the observed locator sets of size <=f. Choose A_j monic of degree
f vanishing there, filling surplus degree arbitrarily. Let O be the
observed opened label set and T the ordered list of tested labels.
For any vector v in L with v_O=0, simultaneously translate
    K -> K+v,
    P_0 -> P_0+A_0 v,
    R_j -> R_j+(A_{j+1}-A_j)v.
This is a measure-preserving bijection on all hidden randomness for
that history: initial lower coefficients can be translated freely;
the added refresh difference has degree <f and every coefficient
in L. The state P_j changes exactly by A_j v, preserving all
captured rows; all authorized openings likewise remain fixed.
MDS projection onto O union T is surjective since |O|+|T|<=s.
Thus any desired change to the true tested coordinates is possible
inside the fiber, while preserving other observations.

For adaptive Test choices, fix a full Fake transcript including
its challenge values V_T and its capture/open/Test actions. The
translation does not change Fake replies; every action and branch
has the same distribution because all earlier observations remain
as recorded. This applies to externally randomized observers or
quantum computation on classical transcripts: conditional on that
path the same classical inputs drive the same transitions and the
same final side-information law. Hence inside that transcript
fiber the true K_T are jointly uniform, and match V_T with
probability Q^{-|T|}. In the real experiment the weight of each
compatible underlying path equals its fake weight times
Q^{|T|} times the indicator all true Test replies match the fake
record. This follows by comparing the product of conditional reveal
probabilities; it remains valid when the action schedule or number
of tests depends on earlier replies. Averaging over a fixed fake
transcript yields the same transcript probability in Real as Fake.
This is a perfect bounded-context adaptive guarantee; it does
not imply simultaneous privacy of the entire unopened list when
more than h entries are tested.

## Scope example, prior work and reproduction

For 64 initial worker locators, f=4, M=64 stable contexts, o=4
authorized opens and h=1 test, use 32 independent lanes over GF(256)
to handle 32-byte ideal key strings. The lower proof extends with
each context an F^32 column: uniform key vectors and interpolation
are lane-wise, so the entropy lower bound is multiplied by 32
even if the refresh law correlates across lanes. This changes per-boundary hidden
refresh entropy from 8,192 bytes of independent per-context masks to
640 bytes, exactly optimal in this model. Over 15 boundaries it is
122,880 vs 9,600 hidden entropy bytes. Initial state entropy, full
context row storage and online/installation traffic are unchanged in
this calculation. This is an entropy comparison, not a wire-saving
claim; no distributed generator, extra dealer allowance or side
channel is covered. Allow all other keys to be opened and the savings
disappear completely. Public initialization-independent data D is
already conditioned; later disclosures, leaked refresh differences
or arbitrary key-dependent public commitments can lower posterior
entropy and are not part of the proof.

HJKY, CRYPTO 1995
https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF supplies
polynomial proactive resharing; modern active qualification/channel
healing take additional machinery, e.g. https://eprint.iacr.org/2023/942.
Classical Reed–Solomon threshold/ramp techniques are used, not invented
here. The narrowly scoped result is the exact additive entropy limit
under a cumulative context opening/test budget.

FIPS 203 Table 3 https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf
gives ML-KEM-768 encapsulation key 1184 B, decapsulation key 2400 B,
ciphertext 1088 B and shared secret 32 B; algorithms 20–21 define
Encaps/Decaps at the ordinary interface, not independent policy-context
keys as modeled here. NIST IR 8214C
https://nvlpubs.nist.gov/nistpubs/ir/2026/NIST.IR.8214C.pdf §10.2 and
Appendix A.2.2 distinguishes threshold K-PKE from optional higher-level
ML-KEM, with functionally equivalent outputs for submitted modes.
Ta–Liu–Chau–Wang, ePrint 2026/2220
https://opencryptology.org/2026/2220 presents an MPC-compatible
ML-KEM path and a separate modified KEM with a QROM analysis. Neither
the contextual budget nor the entropy theorem is a reduction for
chosen-ciphertext queries, context authentication, the FO step,
common-key threshold ML-KEM, or any concrete post-quantum encryption.
No broad novelty or standard performance claim is made.

Run python3 check.py and ordinary Lean 4.27.0 ContextRefresh.lean.
Python compares 5,103 exact adaptive Real/Fake transcript counts
per side in F3, including an insufficient-rank negative control,
and checks 2,592 F5 raw-capture/open/two-target cases. Lean verifies
a finite F3 two-projection table and byte arithmetic, not the
entropy/simulation theorem, with no axioms.

The leading-coefficient model is equivalent to the usual constant-coefficient
Shamir coordinates for these nonzero locators: the reciprocal map
P(X) ↦ X^f P(1/X) sends leading coefficient to constant coefficient,
and transformed readings at reciprocal locators are known nonzero scales
of the original readings. This is a change of coordinates within the ideal
polynomial model, not a reduction to any deployed threshold KEM.
