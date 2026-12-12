# Exact static-supervisor fallback for dual-domain key custody

A perfect secret-sharing result, with an abstract independently
KEM-wrapped implementation path. Not a new KEM or stronger cipher.

## Access structure and exact result

Let P be n_P post-quantum-worker slots, C be n_C other independent-role
slots, and S one static supervisor identity. Fix 1<=p<q<=n_P and a
classical-role threshold 1<=c<=n_C. Let g=q-p. Authorized coalitions are
exactly those satisfying either
    (#P>=p and #C>=c)    OR    (#P>=q and S present).
The first is routine, the second is classical-role-independent
emergency recovery. The group name "classical" denotes the role;
example envelope computations can use ML-KEM for either role.
All shares are per record, including S's; the identity may have
a long-term receiving key, but no reusable fixed mask secret
is assumed across records.

The ideal interface is perfect static secret sharing: for uniform
key K of entropy L>0, each authorized coalition reconstructs exactly
and every other coalition has zero information about K. The public
descriptor D, if any, is already conditioned; require H(K|D)=L
and correctness/privacy conditional on it. Complete local shares
are the unit of exposure and individual storage. This theorem
does not model interactive on-demand dealer assistance, adaptive
malicious recovery, reusable externally protected hidden state,
or computational compression of the abstract shares.

For any individual classical worker T and any g-subset G of PQ
workers, their individual normalized share entropies satisfy
    H(T|D) + sum_{i in G} H(P_i|D) >= (2g+1)L.
Even more strongly this inequality holds conditional on the joint
share W of any c-1 other classical workers. Each relevant worker
and supervisor has at least L share entropy. In particular if a
and b denote PQ and classical role capacity caps respectively,
the exact role-symmetric feasible region (as normalized caps) is
    a>=1, b>=1, supervisor-cap>=1, b+g*a>=2g+1.
Boundary endpoints are (a,b)=(1,g+1) and (2,1), with S cap 1 in
both. Exact ratios on the segment are attained by lane allocation
at matching rational granularity. Equivalently the limiting
optimal maximum-share information ratio is (2g+1)/(g+1).
Lower bounds do not assume a linear scheme.

## Entropy derivation

All entropies below implicitly condition on D. Fix W the shares
of c-1 classical workers other than T; fix any g PQ workers G,
and choose p other PQ workers P0 disjoint from G. Denote sets
of workers by the corresponding tuple of their shares. Any
coalition W,P0,G without S and T is unauthorized, so
    H(G|W,P0,K)=H(G|W,P0).
For each i in G, the coalition (S,W,P0,G without i) is
unauthorized: it has only q-1 PQ shares and c-1 classical
shares. Adding i achieves the emergency threshold. Its
conditional mutual information about K is therefore L,
implying H(P_i|S,W,P0,G without i)>=L. By chain entropy
and removing conditions, H(G|W,P0)>=gL.

Fix P0' a p-1 subset of P0. The coalition (T,W,P0') is
unauthorized; adding any i in G reaches the normal threshold.
Thus I(K;P_i|T,W,P0')=L. Monotonicity of conditional entropy
gives
    H(P_i|K,T,W,P0)
    <= H(P_i|K,T,W,P0')
     = H(P_i|T,W,P0')-L
    <= H(P_i|W)-L.
Conditional subadditivity then upper bounds H(G|K,T,W,P0)
by sum_{i in G} H(P_i|W)-gL. Combine the entropy gap with
mutual information to get
    H(T|K,W,P0)
      >= I(T;G|K,W,P0)
      >= 2gL - sum_{i in G} H(P_i|W).
Finally (W,P0) is unauthorized and (T,W,P0) authorized,
so I(K;T|W,P0)=L. Therefore
    H(T|W) >= H(T|W,P0)=H(T|K,W,P0)+L,
which is the promised strong inequality. An individual
essential participant already needs at least L entropy by
using any coalition for which adding that participant
changes unauthorized to authorized; such a coalition exists
for every PQ worker, every C worker and S.

In particular when a=1 (all PQ shares ideal), classical
shares must cost at least g+1 times the key entropy even
for nonlinear sharing. If all classical shares are ideal,
averaging over PQ g-subsets forces mean PQ entropy
at least 2L (and then any uniform PQ cap must be >=2).
Since an equal cap x must satisfy (g+1)x>=2g+1, the
minimax consequence follows. No complete asymmetric
capacity-region assertion is needed; nevertheless averaging
over all g-subsets and then over all T shows the same
inequality for role mean entropies, enough to minimize
the sum of individually packaged shares even for
asymmetric capacities.

## Explicit perfect realizations

Work one lane over a finite field with enough distinct nonzero
worker locators and (in the thin PQ scheme) g auxiliary locators
outside the PQ worker set. Zero is used for all encoded secrets.
Classical workers' independent Shamir encodings use their own
locator list of sufficient cardinality. An independent random
polynomial with fixed constant and degree <t gives uniform
independent evaluations at any <t distinct nonzero locators,
independent of that constant; the linear Vandermonde system
in the lower t-1 coefficients is surjective. At t evaluations
interpolation recovers the constant. We use these exact marginal
facts rather than merely checking minimal authorized coalitions.

**One lane, thin PQ:** choose U uniform independent of K,
sample a polynomial R of degree <q with constant K-U.
Each PQ worker receives one actual evaluation. S holds U.
The collective C token consists of U and R at g fixed
auxiliary locators. Secret-share each of these g+1 coordinates
independently by c-of-n_C Shamir. At least p PQ evaluations
plus full C token give q evaluations and U; at least q PQ and
S give q evaluations and U independently of C. Verification
for every unauthorized coalition:
* If C threshold is not reached, its incomplete rows are
  independent of the entire token, K, U, and R (conditional
  uniformity for each fixed token with independent lower
  randomness). Without S, any number of R evaluations
  including all of R is independent of K because K-U is
  independently masked. With S, fewer than q PQ rows have
  a uniform law independent of the constant even given U.
* If C threshold is reached but fewer than p PQ workers
  are present, the coalition knows U and fewer than g+p=q
  distinct evaluations. Its view is independent of K,
  whether S is present or not. Even if all classical
  rows are examined beyond their reconstructed token,
  their remaining distribution conditioned on the token
  is independent of everything else. S gives no extra
  information beyond that token.

**One lane, packed dual track:** sample independent U,V.
One polynomial P of degree <p encodes K-U; an independent
lower-coefficient polynomial R of degree <q encodes K-V.
Each PQ party gets one row of each. C is a c-of-n_C
Shamir encoding of U and S holds V. Authorized branches
interpolate their own track. If neither U nor V exposed,
the two masked constants are jointly uniform conditional
on K, even if all polynomial data are observed. If exactly
one mask is exposed, its unauthorized track has only below
threshold evaluations and the other track's entire polynomial
remains independently masked. If both exposed, an unauthorized
coalition has fewer than p PQ workers, hence both tracks
are below threshold, with independent lower randomness.
Incomplete C rows under fewer than c classical workers
and surplus C rows with U known reveal no additional data
for the same Shamir reason as above. This checks joint
privacy, not just independent security of each track.

Visible setup is independent of the lane secrets. To achieve
the line, use fraction alpha of independent key lanes
as thin PQ, the rest packed dual, with 0<=alpha<=1. Then
a=2-alpha and b=1+g*alpha, and S keeps one symbol per
lane. Because the lane secrets are independent, every
unauthorized coalition jointly learns nothing, and any
authorized coalition recovers every lane. Each share
symbol block has full entropy (fresh masks and/or
independent Shamir coefficients); packet size matches
the bound. General pointwise caps above that line need
not use padding. Finite instances use a lane count
compatible with exact alpha; minimax is realized with
g+1 lanes, of which one uses thin PQ. The field size
must also hold all chosen locators; no claim of optimal
bit packing over fields too small for those polynomials.

## Matched KEM-wrapped architecture

For each honest-sender record sample a fresh content key.
An isolated sender creates the shares and gives each
participant one locally packed row payload by an independent
KEM encapsulation plus authenticated encryption bound to
the complete canonical descriptor and intended per-role
participant, using separated key derivation. Bind roster,
suite, role, packet length and record ID in authenticated
metadata with trusted origin; no disclosure of raw KEM keys
to an agent is needed. S and other parties decrypt only
their own field row; an authorized collector reconstructs
given verified current record shares, or returns no plaintext
if not enough approvals. The collector/receiver role,
correct authentication, replay policy and release gating
are separate trust premises, not supplied by Shamir.
Static authorization is embodied by the needed shares;
it does not revoke any data already released by an
authorized coalition.

A precise conditional wire interpretation is the static
passive ciphertext game: fix unauthorized exposed identities,
which see their local shares and receiving secrets. The others
do not. Independently keyed IND-CCA KEM (IND-CPA is enough
when no decapsulation access) and suitable DEM
confidentiality allow one-hidden-recipient-at-a-time
replacement of its wrapped row by a same-length dummy,
with standard per-recipient sum of advantages. Perform
this replacement without changing exposed rows, recipient
identities or public headers. The exposed actual rows
are independent of K by the perfect structure; a
separately described content-encryption game with independent
secret K can then use the DEM's standard security.
No claim for arbitrary decapsulation or modification
oracles, receiver key-substitution, active wrong share
returns, malicious sender or supervisor, roaming
compromise, forward secrecy, or side-channel leakage.
If a quantum adversary already compromises all C role
decapsulation keys, that role counts fully exposed;
normal recovery then needs p PQ shares for secrecy
to fail, not the q emergency threshold. Treating
different component families as additionally independent
assumptions is outside the arithmetic fixture, where
all wrapping sizes are held equal.

For byte comparison, B is content-key byte length, H_i is
the fixed per-participant ciphertext/AEAD overhead, and
framing/signature/payload are identical and excluded.
Equal 1- and 2-lane wrap counts (one per identity) are
required in the comparator, rather than giving it a
separate unnecessary KEM for each branch. Static row
encoding bytes on the frontier are
    sum_i H_i + B[n_P a + n_C (1+g(2-a)) + 1].
For individually encoded fixed-width rows (or conditional
entropy lower bound with prefix-free expected encodings),
minimize this by a=1 if n_P>g n_C, by a=2 if n_P<g n_C,
and any lane mix at equality. It is optimal for the sum
of individual share widths in this exact custody/packing
model even if one proposes an asymmetric distribution;
apply the role-mean lower bound. No lower bound for
network coding/shared ciphertext bundling, nonstatic
policy mechanisms, or ordinary ciphertext-only KEMs.

At n_P=64, n_C=2, p=12, q=13, c=2, B=32, S present
in the roster, illustrative per-recipient KEM ciphertext
1088 B and AEAD overhead 16 B yield:
* common wrapping overhead 67*1104 = 73,968 B;
* thin PQ, row payload 2,208 B, total 76,176 B;
* packed dual track, row payload 4,192 B, total 78,160 B;
* saving 1,984 B (about 2.54% of packed total), same 67
  KEM calls and same cryptographic access structure.
This is a per-record storage / encapsulated-envelope
advantage, not an online share-traffic advantage: the
packed comparator can transmit just the one selected
branch row. There is a tradeoff in loading the C role,
and no token/CPU speed benchmark. Bare ML-KEM has much
shorter wire and none of this multi-role access structure.

## Prior art and non-equivalence

Shamir's original threshold construction
https://dspace.mit.edu/entities/publication/91c51bfc-5678-409c-80c5-44ce8fcdbadf
is the polynomial basis. Metcalf-Burton's king-and-pawns
optimal information measures
https://deepblue.lib.umich.edu/bitstream/handle/2027.42/63729/jmetcalf_1.pdf?sequence=1
already use normalized entropy inequalities and scheme
mixing. That policy permits one king plus any pawn or all
pawns; the supervisor is not an interchangeable extra
pawn here (C plus S alone remains unauthorized), and
making S public destroys an explicit protected mode.
The overlapping proof methods are classical.
Tassa's conjunctive hierarchy
https://www.openu.ac.il/Lists/MediaServer_Documents/PersonalSites/TamirTassa/htss.pdf,
Belenkiy's disjunctive nested hierarchy
https://eprint.iacr.org/2008/018.pdf, and Beimel/Tassa/
Weinreb ideal weighted classification
https://www.openu.ac.il/home/tamirtassa/Publications/iwtasj.pdf
are related but separate access-structure families.
When n_P>q, this policy is not representable by a
scalar weighted threshold: symmetrize any putative
representation over worker permutations within a role,
preserving authorization and strict rejection. With PQ
weight w>=0 and supervisor weight s, all PQ alone
unauthorized and q PQ+S authorized imply s>(n_P-q)w>=w.
A full C coalition plus (p-1) PQ+S unauthorized and
full C plus p PQ authorized imply s<w, a contradiction.
This does not purport to cover all threshold modules or
to certify literature priority for this exact formula.

NIST FIPS 203 Table 3
https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf
gives 1088 B ciphertext and 32 B output for ML-KEM-768.
NIST SP 800-227 §4.6
https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-227.pdf
and the CFRG hybrid framework
https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-hybrid-kems-12
consider assuming one or more sound cryptographic ingredients;
normal hybrid pairs supply a shared key, not an OR of
distinct recovery coalitions. This is a custody wrapper
using exact conditional role release, not a replacement
for an approved combiner, or a new assumption-strength
or stronger KEM claim. No priority inference is made.

## Replay

Run python3 check.py and ordinary Lean 4.27.0
StaticFallback.lean, with a shell using set -e -o pipefail.
Python checks both endpoints against 7,232 actual finite
field coalition rowspaces across g=1,2,3, verifying exact
reconstruction, perfect uniform residual key where
unauthorized, and packet rank; not merely access-minima
fixtures. Lean proves cleared-denominator scalar ratio
arithmetic (propext) and byte fixtures (no axioms), not
the Shannon or conditional encryption proof.
