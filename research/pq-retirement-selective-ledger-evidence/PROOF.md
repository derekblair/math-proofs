# Exact evidence sizes for shared asynchronous closure ledgers

## Model

Use the prior asynchronous closure evidence rule (archive SHA-256
b85dd7ffe538ae361e154e1a4d2100fa6317eff11e2a2a61833537b5b30057ab).
Each stable request is assigned to one recipient. A fenced gate's
bit for a request records actual prior irrevocable recipient
availability, NOT preparing or queueing a token. Bodies and other
dependencies are already available. Fences are permanent under the
approved opaque latest-state model; they promise no raw key erasure.
For request j, F_j is the Boolean function of its d fenced-log
bits: safe if known issued contributions already suffice OR if
even adding all unresolved contributions would not suffice.
A receipt for a recipient selection is the AND of the matching F_j.
Which rows are pertinent is fixed public metadata, not a secret.

First use an exact deterministic simultaneous-message model:
each gate sends one authenticated summary of its own column,
before seeing other messages. The coordinator has no other
input-dependent advice, no joint prover, and cannot interact.
All raw incidence bits may vary independently unless otherwise
stated; gate nonparticipation means the row ignores that bit.
We count logical message values (fixed-width bits if desired),
not signatures or transport. Authentic membership and absence
are against actual complete durable fence logs, never inferred
from omission in an untrusted read. This is a scoped defensive
evidence model, not a KEM or implementation result.

## Exact deterministic quotient

Fix a known selection of rows. For gate i and selected row j,
let A_(j,b) be the set of assignments to OTHER gates' bits in
row j for which F_j is true with local bit b. Let c_j be the
number of distinct NONEMPTY sets among A_(j,0), A_(j,1), and z
be one if any A_(j,b) is empty, zero otherwise. The exact
local alphabet minimum is

    C_i = product_j c_j + z.

A zero factor makes the assertion identically false and then
C_i=1. The empty selection also gives C_i=1.

Given a fixed local column b, the set of other columns
producing a global yes is the Cartesian product of the
A_(j,b_j), by independent rows. A nonempty product is
identified exactly by its coordinate projections. All
combinations of nonempty factor choices are realizable; all
columns with an empty factor produce the one fatal empty
acceptance profile. Distinct profiles must send distinct
messages: a symmetric-difference completion of the other
columns would otherwise leave all messages equal with different
decisions. Conversely send the profile index, of which there are
C_i choices, and the coordinator replaces each input by a
canonical representative of its class. One replacement at a
time preserves the answer with every other column held fixed,
so all gates' local optima are simultaneously achievable.
Fixed-width cost is ceil(log2 C_i), with c_j in {0,1,2}.

### Fixed summaries before any recipient selection

If the same summaries must later give every recipient decision
(or answer arbitrary recipient selection queries, including a
singleton), compute C_(i,p) on rows for individual recipient p.
The exact alphabet minimum is product_p C_(i,p). Local profile
tuples are all realizable by independence; distinct tuples can
be distinguished on the differentiating recipient only. Send
the tuple and conjoin the selected component decisions. Thus a
fatal row can collapse a GLOBAL one-bit conjunction but not the
decisions of other recipients. An external prover with full
data, interaction, and computational binding are not covered
by these deterministic lower bounds.

## No-compression threshold slice and equality

For k-of-(d+ell), with d fenced and ell unresolved, the
safe-row bit at x fenced ones is x>=k or x+ell<k.
If ell>=1 and 0<=a=k-ell-1<k<=d, both local bit choices
have safe completions: all other zeros for bit 0 and all other
ones for bit 1. With exactly a other ones, bit 0 is safe but
bit 1 is in the unsafe middle band. Thus the two nonempty
sets differ per row, and every participating gate must send
N logical bits for N arbitrary rows even for a single
global yes/no receipt. The shared ledger alone cannot
compress this exact simultaneous evidence.

With two fenced gates and one unresolved in 2-of-3, row
safety means their two bits coincide. Closure for selected
recipients is exactly equality of the restricted logs.

* **Only addressed raw bit reads.** An exact reader with
  arbitrary adaptive probes needs 2M reads in the worst case
  for M selected rows: on the equal all-zero input any unread
  bit can instead be one, changing the answer with identical
  replies. This holds for zero-error readers, and for every
  per-log issuance cap b>=1. Reading all bits attains it.
  If b=0 the answer is automatic. No trusted rank summary or
  additional oracle is admitted in this model.
* **Sparse summaries allowed.** If both gate logs are
  independent arbitrary members of a common public family S,
  each summary must be injective on S: if x and y collide,
  choose the other log to be x. A canonical enumerative
  index suffices. For at most b ones out of M the exact
  alphabet is sum_(j<=b) binom(M,j). If different public
  families S1,S2 are used, the minimum at each gate is one
  class per member of S1 intersect S2, plus one fatal class
  if its local family has an element outside that intersection.

Example: three selected recipients, each with 200 requests,
and an issuance cap of 3 per fenced gate across the selection.
M=600 and |S|=36,000,501, so 26 fixed bits per gate suffice
and are necessary in the message model, versus 600 bits
with arbitrary logs and 1,200 total probes in the addressed
read model. This can disclose the entire sparse set; it is
not a log-privacy claim, and excludes authentication overhead.

## Compact computational or statistical comparison

For equality only, authentic frozen authorities can sign
canonical projected-log digests. Use the SAME digest domain
(enrollment, epoch, recipient and canonical roster) on both
gates; bind individual gate identity in the signature,
not in the compared value. Digest equality gives conditional
binding under a relevant quantum collision-resistance
assumption and truthful source attestations, not an exact
deterministic injection. A canonical signed complete Merkle
root per gate can supply selective recipient-leaf membership
proofs (logarithmic paths on a balanced binary tree). Global
roots differing do not rule out equality for the selected
recipient. A proof authenticating an incomplete directory
is insufficient. These commitments should not be sold as
hiding low-entropy logs.

Alternatively after both logs genuinely freeze, sample
independent uniform b-bit public values u_j and XOR u_j for
the log's positive rows. For unequal FIXED logs the
difference is uniform (nonempty symmetric difference), with
collision probability 2^(-b). Honest bound-log evaluation
after seed sampling is assumed. This has fresh public
randomness, unlike exact deterministic messages. Sampling
the seed before adversarially selectable logs freeze is not
covered by the argument. Adaptive audits across a family
must account for their possible pairs (e.g. a union bound
over a finite predeclared family), not claim the single
fixed-pair probability uniformly under arbitrary selection.

The underlying guarantee concerns no NEW decryptable
availability through the guarded API after the authenticated
receipt; it does not constrain later reading of a historic
release or prove source zeroization. The cryptographic
comparison is conditional; exact counting needs no PRF or
post-quantum assumption. Classical context:
[Kushilevitz and Nisan, Communication Complexity](https://doi.org/10.1017/CBO9780511574948),
[Carter and Wegman, Universal Classes of Hash Functions](https://doi.org/10.1016/0022-0000(79)90044-8),
and [RFC 9162, Certificate Transparency](https://www.rfc-editor.org/rfc/rfc9162.html).
No priority, deployment, or cryptographic strength claim.

Replay: `set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
