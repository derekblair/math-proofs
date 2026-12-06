# Exact state for a finite protected admission schedule

This is a scoped state-representation result, not a new KEM, cryptographic
security claim, or claim of priority. [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
specifies ML-KEM and its own random-input requirements. This model does not
change them. [RFC 8937](https://www.rfc-editor.org/rfc/rfc8937.html) is prior
art for randomness hedging; [Memoir](https://www.microsoft.com/en-us/research/publication/memoir-practical-state-continuity-for-protected-modules/)
is prior art for protected state continuity and safe replay. A flat
sequence-window bitmap is [RFC 6479](https://www.rfc-editor.org/info/rfc6479/).
The reachable-ideal count is elementary distinguishability; the point is
a concise exact online realization for an operationally restricted API.

Fix a public authenticated finite dependency poset, epoch, and mapping
from independently authenticated operation identity to schedule index.
The protected gate accepts an index iff absent and all strict
predecessors have been accepted; every other request rejects with one
generic status. Consumed indices form an ideal. Each ideal is reachable
under a linear extension. Distinct ideals are distinguishable by a
single request at an order-minimal element of their symmetric
difference. Thus the semantic state count is exactly the number M of
ideals (formal lower bound in ProtectedAdmission.lean). The proof does
not count state used to store generated key handles, results, epoch,
public schedule authentication, or persistence/transaction machinery.

For a series-parallel poset, singleton rank cardinality is 2, parallel
composition has A·B states, and ordinal sum has A+B−1. Rank the empty
and full ideals first and last, respectively. For parallel composition
encode (ra,rb) as ra+A·rb; quotient and remainder recover the children
exactly. For ordinal sum the states before A has completed use rank ra;
later states use A−1+rb because the full-left empty-right boundary is
shared. The blocked branch rejects immediately; otherwise only descend
the branch containing the requested operation. Induction on the
decomposition proves that the state update corresponds exactly to ideal
admission and consumes an index at most once. The online code touches
at most one root-to-leaf path and requires O(height) arbitrary-precision
arithmetic operations, not O(height) bit complexity. Big ints can cost
more than local bit operations on a bitmap. Public decomposition nodes
are O(n), but counts must be stored at their actual bit lengths.
Example: 16 sequential barriers of 32 parallel authorized operations
make M=1+16(2^32−1), so the ideal-rank state takes 36 bits, versus 512
bits in a flat exact bitmap over all 512 identities.

Safety assumes a linearizable protected transaction that both consumes
an index and installs its one result in a protected destination, with
no pre-commit raw key/ciphertext handle disclosure outside the gate.
Rollback of caller state does not affect this ideal or duplicate the
logical result commit. A crash can lose a response; an output observer
not sharing the transaction cannot obtain exactly-once *delivery* from
this argument. Result lookup/idempotent retrieval, if permitted, must
be separately authenticated and is not a new acceptance. Randomness
health, receiver-side authentication, quantum confidentiality, and
bounded faulty gate behavior are separate and unproved here.

Run python admission.py for exhaustive expression-tree controls up to
seven operations, against an independent bitmap prerequisite
specification. Lean 4.27 plus matching mathlib kernel-checks the
state-count lemma, not the Python, transaction engine, or ML-KEM.
