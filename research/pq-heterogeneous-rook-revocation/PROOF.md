# Exact rook quorums for distributed erasure and revocation

## Model and abstract characterization

This is the same pre-release erasure threat model as the symmetric
raw-share race: a custodian ACK becomes true atomically with a durable
epoch tombstone and erasure of everything from which it could emit the
target share. ACKs do not recall packets already irrevocably dispatched.
A requesting agent controls classical scheduling, can retry/replay,
and cannot create another participant identity, revise the trusted
policy, or alter an honest participant's local state. Failed or exposed
trustees can lie about erasure. Early exposure and fault sets are
lifetime unions for the target attempt, not mobile instantaneous
budgets. Genuine old data already reconstructable is not retroactively
protected.

Let U be the trustee roster, B a downward-closed fail-prone family and
E a downward-closed early-emission family. For monotone grant/ACK
families, every accepted grant G and ACK set A must satisfy

    (G ∩ A) \ (F ∪ P) ≠ ∅      for all F in B, P in E.            (1)

Indeed an honest unexposed common party cannot supply a share after it
ACKs, and did not supply one beforehand. If (1) fails, the common
parties may have already yielded their data or been exposed as
specified, and the remaining grant parties can be delayed out of the
ACK cut and later emit. This is exact for the worst-case abstract
exposure model, in which the fault/early sets may be chosen
independently and any non-ACKed honest participant may still see the
old grant. If the data was already reconstructable at the cut, it is
not a pending-revocation guarantee. Our grid parameter range below
ensures that even the tight bad schedule starts with data still
unreconstructable.

There is a sharp existence criterion for families providing both
solo availabilities (some accepted set avoiding every allowed silent
F), without bounding their cardinalities: for every F1,F2,F3 in B
and P in E,

    F1 ∪ F2 ∪ F3 ∪ P ≠ U.                                     (2)

Necessity: availability supplies G avoiding F1 and A avoiding F2,
and (1) rules out covering the remainder by F3∪P. Conversely use
complements of the fail-prone sets for both modes and take their
monotone closures. This is the usual Byzantine Q^3 argument when
E={∅}, with an explicit additional early-emission family and no
consensus claim.

## Sharp grid frontier

Trustees occupy a q by q grid, with rows and columns representing
two different common fault domains. A line is an entire row or
entire column. The exposed trustees are contained in a union of at
most b lines. The early honest emissions are contained in a union
of at most t lines plus at most s arbitrary cells. Such early
exposure may be chosen independently from the actual faults.
For solo availability all responders outside an arbitrary union of
at most b silent lines eventually reply. This is a separate
availability test, not an extra b lines guaranteed silent alongside
b arbitrary faults. At the safety cut any non-ACKed old state may
be arbitrarily delayed.

A grant accepts any g cells with distinct rows and distinct columns
(a g-rook matching), and all supersets. Assume 1≤g≤q and
g>b+t+s, so that no grant is reconstructable by fault/early
exposure alone. Regard the un-ACKed cells X=U\A as edges of the
complete bipartite row-column graph; let ν(X) be maximum matching
cardinality. Write k=g−b−t−s−1, so 0≤k<q. Then

    A is a valid universal ACK certificate iff ν(X) ≤ k.          (3)

To see the upper direction, adding a line to a cell graph increases
matching number by at most one; adding one isolated additional cell
does the same. Hence every post-barrier exposed cell lies in
X plus at most b+t lines and s cells, with matching size at most
ν(X)+b+t+s. This is at most g−1 when (3) holds.

For sharpness, take a maximum matching in X. If it is not full, add
a line through an unmatched row and use the edge into an unmatched
column. This extends the matching by one. Repeat, choosing distinct
unmatched rows, up to b+t lines, and split the new lines into a
fault part and an early-emission part. If fewer than g edges have
been chosen, add up to s arbitrary unmatched cells; any partial
matching can extend to size g within the full grid. If ν(X)>k
this supplies a reconstructing g-matching. At most b+t+s of its
cells can be exposed before the cut from the designated lines and
extra cells. Since g>b+t+s, at least one recovered share still
needed can be retained among honest un-ACKed parties and sent only
after the barrier. Nonfaulty ACK parties outside the chosen early
sets actually erase their shares. This describes a consistent
symbolic schedule, with no attack on a real system.

### Exact number of acknowledgments, including mixed-domain silence

By [König's matching/cover theorem](https://arxiv.org/abs/2009.03780),
ν(X)≤k means all edges of X are covered by k lines (pad a smaller
cover). A union of k lines contains at most kq cells, achieved by
k parallel lines. Therefore the smallest admissible certificate has

    |A| = q(q−k) = q(q−g+b+t+s+1).                             (4)

Now suppose a specific silence pattern makes a full a-row and c-column
union unavailable, with a+c≤k. A possible X must contain those cells.
Every k-line cover of such an X must include all a silent rows and c
silent columns: a full row not included as a line would require all
q columns in the cover, since k<q, and symmetrically for columns.
If the full padded cover uses A_r rows and A_c columns, its union
has qk−A_r·A_c cells, where A_r+A_c=k and A_r≥a,A_c≥c.
The product is minimized at one endpoint of this interval, giving
m(k−m) for m=min(a,c). Selecting exactly the union of that padded
cover attains the bound. Thus the smallest certificate after
this particular silence pattern is exactly

    q(q−k) + min(a,c)·(k−min(a,c)).                              (5)

Among at most b total unavailable lines, the largest value of the
second term occurs at m=floor(b/2), since k≥b.
If a+c>k (and no coincident line identities) then the silent union
itself has matching number min(q,a+c)>k, so no certificate is
available. For the stated b-line guarantee one needs k≥b. A grant
after b silent lines is possible iff g≤q−b: the worst placement
is b parallel lines, while deleting a mixed a-row/c-column union
leaves a (q−a) by (q−c) complete rectangle. Thus the full feasible
frontier for both solo operations in this access class is

    2b+t+s+1 ≤ g ≤ q−b,
    equivalently feasibility requires q ≥ 3b+t+s+1.              (6)

For arbitrary arrival schedules, no waiting-for-a-favored-diagonal
assumption is needed. Grant finishes at the first response prefix
whose cell graph has a g-matching. Revoke finishes at the first
ACK prefix whose complementary graph has maximum matching at most
k. These monotone predicates permit an exact comparison for a named
arrival trace, e.g. binary search over distinct times using a
matching routine. They do not imply absolute latency in an
asynchronous network.

### Concrete strict comparison

For q=8, b=1, t=0 and s=1, choose g=7. Then k=4 and the optimum
ACK count is 32, even after any one silent line. The grant uses
seven responders, with all 322,560 size-seven rook matchings
available, not one chosen diagonal. For a cardinality-only rule
accepting every g-subset as grant and every r-subset as a cut,
there is a fixed line of q=8 potentially exposed trustees;
choose the minimal possible grant/ACK intersection inside that
line plus the s early cells. For any meaningful pending budget
g>8+s, the previous tight cardinality bound requires g+r>64+8+1.
At the same 32-ACK cut it needs at least 42 grant responses.
A cardinality-only grant threshold of seven is already below the
eight reachable faulty cells and cannot protect the key.
This comparison fixes the same enrolled grid and access requirements;
it does not compare against an independently redesigned deployment
using different thresholds or a smaller/single fixed diagonal.

## Ideal key-mask access structures

A trusted dealer prepares an independent uniform mask R for this
exact immutable attempt and a uniform object key K. A scoped
authenticated KEM/DEM channel to the current recipient device may
prestage U=K XOR R, encrypted for that exact device and context.
The body is separately encrypted once under K. Do not reveal a
dictionary-testable commitment to a hidden share. Authenticity binds
attempt, user/device, enrollment epoch, object/version, and share
identity with the trusted policy; a request does not confer
authorization. Only distinct trustee positions of this attempt
count. Durable local cut state must not roll back, reinstall old
shares, or forget an irrevocable emission record.

Two exact **ideal cryptographic controls**, not deployment proposals:

1. For each exact g-matching, independently sample an all-of-g XOR
   sharing of the same R and provision a separately labeled component
   to each participating cell. A collector choosing one whole branch
   needs g raw mask components. If its full exposed cell set has no
   g-matching, every branch is missing a component. Given a fixed R
   its observations on that branch are uniform independent of R,
   and branches are independent conditioned on R. This realizes all
   matching options jointly, but explicit setup needs
   binomial(q,g)^2·g! branches. Alternatively an additional online
   trusted dealer can instantiate one named matching per actual
   request when that suffices; it does not preserve offline setup
   availability and every share emission must still count in the
   same scope. No amortization across unrelated objects is assumed.
2. Use the dual CNF. A maximal unqualified cell set is the union
   of a prescribed g−1 lines. Indeed König supplies such a cover
   for each unqualified set. Given such a union with a rows and c
   columns (a+c=g−1), any one additional edge outside all those
   lines yields a g-matching: use that edge, pair the a covered
   rows with distinct uncovered columns not on that edge, and
   pair the c covered columns with distinct uncovered rows. Each
   side has the necessary room because g≤q. Distinct line covers
   define different unions since g−1<q. Split R using XOR into
   one labeled component per such maximal unqualified set, and
   give each cell every component for which that cell lies outside
   the set. Then a qualified set gets all components and an
   unqualified set always misses one. This needs
   binomial(2q,g−1) components, and each trustee holds
   binomial(2q−2,g−1). This is exact optimal among direct
   replicated-XOR component schemes: every maximal unqualified
   set must miss some component, and its corresponding nonholder
   set must equal it by maximality. Distinct maxima require
   distinct components. This is not a lower bound on arbitrary
   secret sharing, nor a guarantee of small grant bytes.

At the example size the explicit CNF has 8,008 components
(3,003 held by each position). It saves setup alternatives
relative to DNF but sends/recovers more labeled pieces at grant.
The seven-versus-forty-two figure measures responding **trustees**
under the stated family, not bits, setup, or measured latency.

## Confidentiality and limits

An ideal information-theoretic gate allows adaptive classical requests
from a QPT observer. Give the observer U even if it acquired the
recipient's target decapsulation state: for admissible histories,
the cut ensures its total exposed trustee set is unqualified.
The conditional laws of the observed shares, for every unqualified
set, are independent of R. In the dual CNF this follows because at
least one uniform XOR component is missing. In the DNF it follows
branch by branch as above. The common joint distributions for
unqualified sets are consistent under marginalization. Thus for each
classical transcript prefix, even if the next position is selected
adaptively from a quantum computation on prior observations, the
law of its next reveal while still unqualified is independent of R.
The observer's quantum register conditioned on the transcript
therefore has the same ensemble for each fixed R.

A simulator can sample U uniformly and answer that consistent
unqualified view without the challenge K. Then a separately assumed
QPT IND-CPA body AEAD bounds plaintext distinguishability in the
classical interface; integrity and key-distribution transports have
their own quantum assumptions. This does not turn any concrete
standard into a proven quantum-safe cryptosystem by association.
Trustee/device ephemeral state must really erase backups and retained
transport keys; exposures that recover old provisioning count in
the threat set. Requests to alternative attempts that reveal the same
K, compromise of the dealer/policy, authorized plaintext forwarding,
coherent calls, transcript-dependent secret leakage beyond listed
shares, and post-release recall are all outside this guarantee.

## Comparison, checks and reproduction

- [Malkhi and Reiter](https://users.ece.cmu.edu/~reiter/papers/1998/DC.pdf)
  treat fail-prone families and Byzantine quorum availability; the
  ordinary Q^3 condition is prior. [Malkhi, Reiter and Wool,
  M-Grid](https://users.ece.cmu.edu/~reiter/papers/2000/JoC.pdf)
  forms quorums from unions of full rows and columns to bound load and
  availability. Here compute an asymmetric exact erasure cut against
  every rook grant under structured faults and pending emitted shares,
  with mixed silence counted exactly. No priority claim.
- [Ito, Saito and Nishizeki](https://onlinelibrary.wiley.com/doi/abs/10.1002/ecjc.4430720906)
  already give generic sharing for arbitrary access structures. The
  formula controls above are instances; the grid structure and
  optimizing the ACKs, not a new secret-sharing primitive, give the
  comparison.
- [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) defines
  ML-KEM and [RFC 5116](https://www.rfc-editor.org/rfc/rfc5116.html)
  the AEAD interface. These components and an appropriate authenticated
  integration are assumptions for envelopes, not demonstrated here.
- Prior centralized per-device batch and symmetric raw-share race/ramp
  lanes did not include the matching-qualified structure. This result
  does not dominate their costs or give a faster general cryptosystem.

Lean verifies the exact abstract fail-prone family equivalence,
the unused-coordinate augmentation, general line-count
safety bound on rook sets, scalar availability algebra, and worked
comparison. It does not formalize König's theorem here, the full
parametric cut/optimization proof, or the cryptographic simulation.
Python independently checks every un-ACKed graph for q=2,3,4 using
both literal grant matchings and matching DP, all silent unions in
small grids, direct added-line maxima for q≤3, exact maximal
unqualified sets for q≤3, and all two-bit views in a toy CNF. No
network, actual keys, real policies or target services are used.
