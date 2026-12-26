# Matched streaming workspace and nonlinear ideal extraction lower bound

## Fixed defensive setting

Keep the exact rotating Cauchy catalogue from the preceding
construction (archive SHA-256
1728603f7f6c1728c91fb8e03efe74039c1e9c9ba6d61a8b7368d66e64acf3ae).
There are ell seed lanes, f<ell allowed cumulative raw captures,
and r=ell-f owners in each complete stripe, whose f other lanes
are hubs in that stripe. The per-owner key is

    K_i = X_i + sum_(h in H) a_(i,h) Z_h

with a_(i,h) nonzero Cauchy coefficients and every square minor
invertible. X_i is the distinct owner cell and Z_h is the shared
hub basis cell. A protected object has the same mandatory
owner-plus-hubs authority set, and at most f RAW captured lanes
are counted cumulatively. The adaptive rank security argument
continues to allow all distinct other visible Opens. No original
key label, graph authority, raw capture definition, or enrollment
cost is changed.

A sealed batch evaluation evaluates each intended key and sends
it to a trusted write-only sink. This evaluator cannot use the
sink as readable temporary state. Other leakage channels are
not supplied. Its normal API and computational QPRF assumptions
are as in the prior construction. An asynchronous externally
visible partial computation could change the transcript and is
not the model here.

## Strict same-model workspace improvement

For each stripe evaluate just its f hub cells and keep them in
protected scratch. For every owner in turn evaluate that owner's
cell into one accumulator, accumulate f field multiply-adds,
emit the exact object value to the sealed sink, then discard
the accumulator. Erase the f temporary hub values when changing
stripes. These are the original per-stripe basis labels: none
is recomputed and no key values or correctness criteria change.

This uses f words between emitted keys and f+1 protected
word-level slots including the accumulator, assuming an abstract
field multiply-add can update that slot in place. It excludes
the internal scratch of a PRF evaluator or the actual field
arithmetic implementation, resident seed storage, authentication
state, and other protocol costs. This is an exact bound on
additional basis/accumulator workspace in the declared evaluation,
not a hardware claim.

At 64 lanes, 16 complete stripes, four hubs and 960 keys:
1,024 lambda-bit PRF calls and 3,840 field multiply-adds as
previously; now 128 B of inter-key basis scratch and 160 B
including one 32-byte accumulator, rather than a 64-word
(2,048 B) full stripe basis buffer. Streaming is 16 times
smaller between keys, or 12.8 times counting the accumulator
against the previous basis-buffer figure. Provisioning, resident
seed and public graph row cost remain the same. There is no
claimed wall-clock speedup, or availability from persisting
partial output across crashes.

## Optimality of inter-key scratch in an ideal read-once evaluator

For a lower bound abstract away the primitives. Treat each
basis cell as an arbitrary element of a field q=2^lambda.
The evaluator must be exactly correct for all assignments.
It can query each hub/owner cell at most once (whether calls
are interleaved within/across stripes), uses arbitrary nonlinear
state, and can choose output order adaptively. Its only input
channels are its read-once cell queries and predetermined
public metadata. Each distinct key must be emitted exactly
once, with its ID. The sink cannot be read. The protected
state measure includes the ENTIRE useful resume state:
control coordinates if data-dependent, query/address logs if
read back, and any variable correlation with queried cells.
Any external readable memory of those functions would be
another stored resource and must also be counted. Fix public
coins and use a deterministic exact evaluator; any zero-error
randomization may likewise be fixed at a successful tape in
this finite exact-input scope. When f=0 the hub bound is zero.

Fix a stripe of r>=f+1 owners, and fix all input values
except that stripe's hub vector. For every hub input,
consider the point just after the first emitted key from
the chosen stripe. All its f hubs have been queried: if a
hub were unread, varying just its input cannot change the
query/history up to this emission but must change that key
by its nonzero coefficient. Thus no future distinct query
can retrieve any of these f hub inputs. All other potential
future answers, even with adaptive ordering, are fixed by
the fixed other inputs. If two different hub assignments
gave the same resume state at their respective cuts, the
entire future sequence of values and IDs would be identical.
Each of these cuts omitted exactly one output from the
chosen stripe (the first already emitted), so equality of the
remaining IDs forces the same omitted owner. The remaining
r-1>=f Cauchy rows determine the hub vector once their
fixed owner cells are subtracted. Thus the hub vectors could
not differ. The set of resume states has at least q^f
possibilities, requiring f lambda protected bits.
This is a worst-case lower bound at one inter-key event,
and the streaming evaluator attains it.

A sharper statement about transient scratch holds if the
first output ID is fixed in advance and the model separates
cell acquisition from output emission, that is, there is a
state immediately after the last required input read and
before the first output. At the cut immediately before that
first output in the chosen stripe, all f hubs and the first
owner cell must have been read. Fix all other cells. Futures
are identical from any two equal resume states after
conditioning these fixed inputs. All r output keys now
remain, and their vector determines f hubs by the r-1 other
rows and then the first owner scalar. Hence the state has
at least q^(f+1) values and requires (f+1)lambda bits at that
point. This applies to fixed output order, separate input
and emission, and no hub/owner reread. It is not asserted
for a machine operation that atomically integrates a fresh
cell answer into an output without any counted intermediate
register, or for adaptive first-ID transient accounting.
The exact common claim is the preceding f-word inter-key
optimum even without a fixed order.

## Matched call-count lower bound beyond linear basis maps

The following distinct argument explains why changing to a
nonlinear map of the same ideal cells cannot save extraction
calls if one keeps cap-free PERFECT privacy in the ideal model.
It is not a computational lower bound against all PRFs.

For each lane let its ideal table consist of independent
uniform lambda-bit cells, independent across lanes. A batch
evaluator may use any adaptive, nonlinear computation of the
cells. Public parameters/coins are fixed independent of table
secrets. All private entropy used for the batch comes from
these cell replies: no uncharged private randomness, correlated
setup, or unmetered wider extractor response is allowed.
A call for an already obtained label repeats the same cell
and counts no new entropy. Count distinct queried cells,
or count all PRF calls which is at least as many. Assume
termination and finite expected calls. The chosen raw lane
capture set is read-only with respect to this batch workload
(evaluator is not told F in advance, and we can choose F
after evaluating this same batch); it gives the adversary
the ideal tables of those lanes. Require that for any fixed
set F of f lanes, the complete m-key vector be uniform
independent of its captured tables, even after retaining
all OTHER authorized Opens in a Test experiment. This is
the same full independent ideal target that the Cauchy
rank layer realizes. Requiring exact single-target uniformity
given all other keys suffices for this full condition:
at every fixed captured input with positive probability,
conditional probabilities are constant along each coordinate
fiber, so positivity propagates through the full product
and all key vectors have the same probability.

Let Q_i be the random number of distinct cells queried in lane i.
Fix public coins and the captured tables for F. The sequence
Y of replies at newly queried outside-F cells is a terminal
prefix-free reply transcript: the evaluator is deterministic
given these replies and fixed tables, can reproduce all
addresses, and already knows how to answer repeats. Once a
prefix terminates this simulation, no longer terminal reply
sequence can have that same prefix. Every new outside-F
reply is uniformly random even when its unused address was
chosen adaptively. Each terminating sequence of length k
thus has conditional probability q^(-k), and

    H(Y | public, tables_F) = lambda E[sum_(i notin F) Q_i].

Equivalently derive the identity by summing conditional
information in fresh replies; it remains valid for random
length by finite expected length. Since the key vector is
a deterministic function of this simulation and the captured
tables, exact conditional uniformity entails

    E[sum_(i notin F) Q_i] >= m.

This holds for every F. Averaging over a uniformly random
f-subset (or deleting the f largest expected Q_i) yields

    E[sum_i Q_i] >= ell*m/(ell-f).

For 64 lanes, 960 keys and f=4 this is exactly 1,024,
achieved by the streamed Cauchy construction. If the number
allocated per lane is a fixed integer, the stronger sorted
integer bound m+f*ceil(m/(ell-f)) continues to hold.
Both arguments allow nonlinear combinations of ALL extracted
cells and the expectation argument even adaptive allocation.
Entropy argument counts no extra seed/key randomness because
it is forbidden by the declared ideal architecture. A longer
PRF/XOF invocation, independent private lane inputs, secret
compression with only computational guarantees, or a rotated
basis with new trusted entropy changes the resource or ideal
privacy model. Also, the ideal exposure identifies the WHOLE
chosen lane table; proving an entropy bound from only a
short PRF seed in a computational hybrid would be invalid.
This is not a universal bound for standard encryption/KEMs.
FIPS 203 is unchanged, and no verification of actual seed
erasure or sealed hardware is implied.

The transcript step is classical prefix coding/information
accounting, and the Cauchy rank bounds are classical; see
[Plank and Xu](https://web.eecs.utk.edu/~jplank/plank/papers/NCA-2006.html)
for the coding precedent and [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final)
for the external KEM context. The scoped results concern
matched batch workspace and exact ideal extraction constraints.
No priority or deployment claim.

Replay `set -euo pipefail; sha256sum -c SOURCE.sha256; node control.js | diff -u REPLAY.log -`.
