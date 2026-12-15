# Side-data boundary for context-key refresh and authenticated encryption

This is defensive ideal-model mathematics and a synthetic separation.
It does not target any real cipher or system, and does not supply a
threshold ML-KEM implementation.

## 1. An exact key-test guarantee need not compose with uncharged ciphertexts

Model: n>=2 workers at distinct nonzero locators in a finite field F,
two epochs, at most one full current worker-row capture per epoch,
two separate authenticated context handles, no authorized raw key
opens, and one context-key Test. Each context i has a uniform
independent two-coordinate key K_i=(S_i,T_i), and starts with
independent uniform lower coefficients of sharing polynomials of
degree one. Coordinates may themselves be vectors of base field
lanes. Sample independent uniform a,b, and add constant refresh
vectors R_1=(a,b) and R_2=(b,a) in the two contexts. This is an
entropy-optimal vector-valued refresh for this narrow key-only game.

For distinct worker locators x,y captured in the two epochs, the
normalized observable obtained by subtracting their rows is, after
choosing orientation,
    Y_i = R_i - D K_i,   D=x-y != 0.
The initial observed row is independently uniform given K and the
refresh. Since K was independent uniform, Y is independent of R;
each context vector R_i individually uniform implies each true K_i
individually uniform conditional on all captured rows. The same holds
if the same worker is captured twice (then rows reveal just R and an
initial mask). More generally for any adaptive one-Test transcript
with at most one row per epoch, the key-shift fiber proof from the
bounded-context key-test theorem applies: the vector subspace of
pairs (v,swap(v)) projects surjectively on either context, and
degree-one root-polynomial differences act as common scalars.
In the Fake experiment keep its Test reply fixed during these
translations; the true tested key stays uniform conditional on
that complete fake path. Real/Fake comparison is exact.
No key-dependent public ciphertext was available in this premise.

Now consider a purely synthetic standard authenticated-encryption
primitive built from any nonce-respecting IND-CCA authenticated
cipher Base under a uniform S key, of the same key length as S_i.
Under fresh key (S,T) with independent uniform components, output
(T, Base.Enc_S(message, uniquely encoded AAD with T)). Decrypt only
if the parsed prefix equals the stored T, with the same AAD rule,
then delegate to Base. Use a canonical, length-unambiguous prefix
encoding. A reduction samples T itself and delegates Base queries,
so this primitive retains conventional nonce-respecting single-key
IND-CCA (and ciphertext integrity if Base has it). An altered
prefix cannot reach the base challenge decryption query. This is
not a key-hiding or side-information-resilient primitive; IND-CCA
never required an independent unused component of the key to
remain secret.

Use the very same primitive in both contexts, with distinct
authenticated context labels and its required nonce discipline.
A legitimate public artifact from context 2 contains T_2, even if
context 2 was never raw-opened. The normalized capture relations
imply
    S_1 = T_2 + (Y_{2,2}-Y_{1,1})/D.
Thus in this expanded synthetic transcript the effective base
encryption key in context 1 is determined. Context-1 messages
cannot be confidential in this experiment; e.g., the two distinct
chosen equal-length message distributions have disjoint observable
supports wherever correctness is exact. If Base admits negligible
correctness error, the same distinguishing statement holds up to
that error. The computation is a countermodel to a generic
composition implication, not an assessment of any deployed cipher.
No authenticating identity is forged; distinct domains and
approved use do not undo conditional links between keys. Every
stable K_i was independently sampled at initialization; correlation
emerges only after conditioning on refresh/capture observations.

## 2. Sufficient compositional contract with live-context accounting

Suppose an ideal key-release/capture mechanism gives adaptive
(o,h) real/fake equality: at most o distinct genuine key openings and
h distinct protected-context key Tests. Fix an encryption wrapper
where each externally visible key-dependent operation is generated
by the wrapper under that context's true key (with nonce rules and
canonical context-bound AAD; a refresh preserving that key does not
reset its nonce-use state). In the upper guarantee every live
context is classified irrevocably at its first key-dependent
operation. At most o ordinary live contexts plus h protected live
contexts are ever touched, counting across all epochs. Ordinary
contexts may be raw-opened; protected contexts may not. Public
metadata independent of true keys and refresh beyond simulated
observations can be passed through free. Third-party true-key
artifacts outside wrapper control do not meet this premise. Also
require that protected-context artifacts (and their verification,
high-level decryption and other observable functions) are publicly
computed from the declared base IND-CCA oracle transcript or have a
separately proved simulator in that base game. Merely charging a
protected context does not permit arbitrary key-dependent outputs.

A simulator uses a genuine Open internally for each ordinary
live context, even where this value need not be emitted outside.
It uses a Test internally for each protected live context on
first use and stores that value for all later crypto operations.
No key values are leaked except at explicitly ordinary raw opens.
It can implement every countable classical operation including
adaptively scheduled encryption/decryption (excluding the exact
challenge ciphertext/nonce/AAD query in its protected context)
and context-bound side artifacts from these supplied keys.
In the Real key experiment this is the original wrapper; in
Fake it is the identical wrapper with jointly independent uniform
protected keys. Exact key-test equality transfers through this
deterministic/randomized interface. Encryption of a left/right
challenge in each protected context can now be changed one context
at a time: standard single-key IND-CCA reductions implement all
other independent tested keys locally and relay the target
context's encryption/decryption queries, giving the sum of at
most h single-key advantages in the stated classical-query model,
assuming one LR challenge per protected context (or the matching
multi-challenge notion). This last step is computational, not an
information-theoretic property of the underlying cipher. A QPT
adversary is covered only if the exact game and base assumptions
permit QPT with classical oracle access; no coherent CCA or QROM
conclusion follows.

The sufficient contract does not support retroactive first-use
classification, arbitrary later reclassification into a
challenge context, or counting only explicit raw opens while
an unbounded number of other true-key ciphertext contexts are
observable. The separation is a precise statement that ordinary
single-key IND-CCA plus the key-only theorem cannot **generically**
justify such uncharged operations. It does not say every useful
primitive leaks a meaningful subkey, or that a sharper simulator
could not prove a larger budget with specific extra machinery.

In a purely affine submodel an exact check is available. Let the
uniform hidden linear source be Theta (initial coefficients and
refresh generators) and the fixed capture/public-side records be
the linear-affine observation L Theta; let the demanded residual
key be Q Theta of d independent coordinates. Conditional perfect
uniformity holds iff rank of the matrix stacking L,Q minus
rank(L) equals d. Proof: a uniform conditional affine fiber has
direction ker L, and Q is uniform on its image of that kernel.
Apply only to the declared linear outputs and uniform sources,
not arbitrary ciphertext algorithms.

## 3. Exact heterogeneous entropy under fixed within-context leakage

A useful positive special case: each context independently
contains a uniform key vector over a common field of size q.
Public setup always reveals a fixed within-context linear
projection of that vector. Rebase each context independently
so the exposed coordinates are its published prefix and its
residual key has d_i unknown coordinates. In this section a
Test returns the residual vector only, and whole-key Open
adds only its residual vector. This does not protect the
already public coordinates or manufacture 256-bit strength
from a shorter residual key. Cross-context linear disclosures
do not fall in this section and should be analyzed by an
explicit combined rank or a suitable separate proof.

All other assumptions are as in the saturated additive model:
degree-f sharing polynomial per lane, n>=f+1 distinct nonzero
locators, E epochs, at most f full current-worker snapshots per
epoch, no boundary delta probes, uniform initial lower
coefficients independent of all keys, and entire additive
lower-degree refresh array sampled independently of initial
polys conditional on public setup/known key coordinates. Its
law can be arbitrary, nonuniform, and correlated across
boundaries and lanes. Let s=o+h<=M, h>=1. The exact minimum
fresh conditional entropy is
    (E-1) f log_2(q) * sum of the largest s values d_i,
when the needed MDS subspaces exist (e.g. all needed lengths
<=q). The lower bound does not need this field-size condition.

For the lower bound repeat isolated-boundary interpolation.
Given f observed rows and any leading key, each epoch polynomial
can be written I_j+A_j K with I_j known lower-degree interpolant
and A_j monic root product. Choose f root-product differences
D_i forming a basis of degree <f by swapping out one locator
from a fixed f-set and inserting a fixed extra locator. Their
values on the fixed f-set are diagonal and nonzero. Hold capture
set constant before and after the chosen boundary, switching
only by this selected D_i. The observed differences expose every
other coefficient block of every lane, and expose all published
lanes even in this coefficient block (their leading K is known).
For residual coordinates of the chosen block, the only remaining
observation is Y=R_*-K_res, where K_res is independently uniform
and therefore Y independently uniform given all refresh state.
An authorized Open fixes whole residual coordinate groups of
R_* via Y. Real/Fake equality for target residual groups forces
uniform conditional projections on any s context groups, by
individually testing the first o (conditioning on an increasing
opened set of earlier groups) and jointly testing the final h.
Thus conditional entropy of this coefficient block given all
others and all public-lane refresh values is at least the sum
of the largest s group widths times log_2(q). Sum over all
(E-1)f blocks by the entropy chain rule. This proof charges only
hidden residual entropy, and even allows conditioning on all
of the already determined public-lane refresh values.

For the upper bound, for each hidden position l present in
m_l = number of contexts with d_i >= l, sample independently a
uniform vector from a length-m_l MDS evaluation code of
dimension min(s,m_l). Do so for each polynomial coefficient
and each boundary. Public positions need no new random mask.
The exact sum over l of min(s,m_l) equals the sum of the s
largest widths by counting the first s sorted groups' positions.
For each realized complete transcript, use the ordinary monic
root-polynomial translations independently by residual position:
the projection of that position's MDS space onto every set of
at most s eligible labels is surjective. Opened groups can be
held fixed, each tested group's present positions shifted in
arbitrary ways, and captured rows kept fixed. Public positions
stay fixed. The Fake-fiber likelihood coupling then gives exact
adaptive equality (even with post-Test actions) by the previous
context-key theorem: any desired complete true Test vector has
uniform weight inside the Fake observation fiber, canceling the
product of independent fake challenge probabilities. In
particular this construction does not mix a publicly exposed
coordinate of one context with a protected coordinate of another.

## 4. Scope, comparisons, and replay

* Single-key security versus related-key security is classical:
  Bellare–Kohno, EUROCRYPT 2003,
  https://www.iacr.org/archive/eurocrypt2003/26560491/26560491.pdf.
  Bellare–Boldyreva–Micali, https://cseweb.ucsd.edu/~mihir/papers/musu.pdf
  analyzes ordinary multikey hybrid accounting in its primary
  PKE model. The distinctive boundary considered here is
  correlation created by conditioning on multi-epoch threshold
  capture, and unresolved key-dependent uses outside the
  simulator's allowed context allocation.
* NIST SP 800-38D https://csrc.nist.gov/pubs/sp/800/38/d/final is
  a concrete AEAD interface (GCM, with its particular nonce rules).
  We do not claim the synthetic appending construction is GCM
  or exhibits a flaw in a standard algorithm. RFC 9771
  https://www.rfc-editor.org/rfc/rfc9771 separately distinguishes
  key or full commitment from ordinary AEAD security. Neither
  label binding nor key commitment alone supplies the exact
  conditioned independence used here.
* HJKY https://www.cs.cornell.edu/courses/cs754/2001fa/339.PDF is
  classical proactive sharing. NIST FIPS 203
  https://csrc.nist.gov/pubs/fips/203/final treats ML-KEM as a
  computational encapsulation scheme, with 32-byte shared
  outputs and no native per-object approval policy. NIST IR
  8214C https://csrc.nist.gov/pubs/ir/8214/c/final calls for
  functional threshold schemes. This work only studies the
  hypothetical exposure/custody layer, not threshold re-creation
  of those operations or a standard encryption priority claim.

Run python3 check.py and pinned ordinary Lean 4.27.0 ScopeSideData.lean.
Python exhausts F3 joint source configurations, confirms each
single key's exact conditional uniformity before the additional
artifact and gives the disjoint synthetic ciphertext distributions.
It checks raw F5 weighted capture/Open/pair-Test ranks across all
216 capture schedules. Lean proves only a finite F3 crossing
identity and striped arithmetic, not the full crypto/entropy
claims.
