# Pointwise availability: exact timed-envelope resource frontiers

## Model and security boundary

Discrete public time. An uncompromised authority generates independent KEM
keypairs, publishes authenticated public keys ahead of time, and installs each
recipient secret only on a declared closed integer lifetime I=[s,e]. A
secret is genuinely erased outside I; snapshots capture all recipient
credential state at that time, not the authority, a dedicated secret store
outside the snapshot boundary, sender keys, archived plaintext or application
key caches. A cohort has identical credentials; no nonidentical-cohort
collusion or hardware rollback model. A job has an availability interval
A=[a,b] and a permitted exposure guard G=[L,R] with A⊆G. It publishes a single
immutable authenticated envelope. At each individual time t∈A the local
recipient must recover its session key from the public envelope and its
then-live credential set. The recipient need not use the same branch at
different times. It must not depend on previous observation of the key.
Noninteractive retrieval from a previously published envelope is meant;
credential installation/erasure is still trusted state evolution. Allow
arbitrary cryptographic combinations of independently wrapped, registered
credential secrets but no other effective private decryption input.
We count every registration, and every fresh KEM wrapper invocation.
An observer may pool full snapshots at any times outside G, and never has
legitimate access to the target's in-window plaintext, key, or equivalent
API result. These exclusions are explicit, not outcome claims.

## 1. Safe-cover characterization

Call a credential safe for a job iff its whole lifetime is contained in G.
At any t∈A, if a live credential is unsafe, its contiguous lifetime contains
L−1 or R+1. Thus if no safe credential is live at t, the pooled snapshots
at (L−1,R+1) contain all credentials on which correctness at t depends.
From these secrets, together with the same public time/inputs, one can run
the corresponding authorized recovery algorithm. Correctness and secrecy
are then incompatible. Therefore at each t∈A at least one safe credential
must be live. This holds even when the existing construction uses arbitrary
monotone or nonmonotone combiners: the pooled observer can locally form the
exact authorized state for time t using its exposed secrets and public
schedule, not merely test a monotone policy on a superset.

Conversely, if safe committed intervals cover A, place an independently
generated envelope component for each chosen covering credential. Each
component recovers the same fresh job key; a recipient uses one live
component. Every outside snapshot misses every covering secret. Conditional
cryptographic justification is below. Thus safe cover exactly characterizes
registry feasibility, and for a given registry the minimum wrappers per job
are exactly the minimum size of a safe subcover (any used credentials must
include such a subcover). A fixed-registry subcover is computed greedily,
choosing among intervals covering the first uncovered tick one reaching
farthest to the right. The usual replacement proof applies: replacing the
first interval of any minimum solution by the greedy interval only covers
more of the remaining suffix. This conclusion does not assume all selected
wraps are available throughout A. The prior whole-retention model instead
forces a single safe covering interval for any feasible job.

## 2. Exact registry, wire and peak-state counts

Take n² jobs with A_ij=G_ij=[L_i,R_j] for strictly ordered
L_1<...<L_n<R_1<...<R_n. Covering tick L_i of job (i,1) needs some credential
whose lifetime starts exactly L_i and ends no later than R_1. Similarly
covering R_j of job (n,j) needs a credential ending exactly R_j and starting
no earlier than L_n. A single credential can satisfy both types only
for the pair (n,1): it must be [L_n,R_1]. Thus at least 2n−1 credentials.
Use the n left boundary intervals [L_i,R_1] and the n right boundary
intervals [L_n,R_j], sharing the central one. For job (i,j), their two
corresponding intervals overlap and cover its full promised lifetime,
and each interval is wholly safe. All boundary jobs can instead use their
one exact-lifetime component.

For cap m≥2n−1, the fewest total wrappers is
W(m)=2n²−min(m,n²). Proof: a one-wrap job needs a credential whose lifetime
is exactly [L_i,R_j], because it must cover each tick but be in the guard.
At most min(m,n²) such distinct jobs are possible; all other jobs cost at
least two wrappers. Extend the boundary registry with exact intervals of
arbitrary missing jobs to attain the bound. All jobs are secure against
arbitrarily many pooled out-of-guard snapshots, conditionally as below.
The strictly stronger *per-wrapper* whole-retention requirement for the
same jobs forces all n² distinct lifetime credentials. One-wrap scheduling
also forces that registry under the present pointwise model. Thus this
comparison holds with identical promised pointwise availability and
snapshot threat; the constraint removed is operational, not adversarial.

Add p as a hard cap on simultaneously live credential pairs:
* At p=1 the exact minimum total wrappers is n³, attainable with 2n−1
  credentials. Any feasible schedule is a disjoint cover of the full
  timeline from L_1 to R_n, because the outermost job needs every tick.
  At every required job start L_i and each R_j+1 there must be a
  credential boundary; otherwise the only available credential crossing
  that boundary would be unsafe. These 2n distinct cuts force at least
  2n−1 atomic segments. Singleton peak is attained by the atomic
  partition, with each job needing (n−i)+1+(j−1)=n−i+j wrappers.
  Their sum is n³. Any additional boundaries can only increase wrappers.
* To attain W(m) when 2n−1≤m≤n², at least m jobs must be singleton and hence
  the m exactly matching credentials must coexist on [L_n,R_1]. Thus
  p≥m, attained by the stated wire-optimal registry. More generally,
  W≥2n²−min(m,p,n²), since singleton jobs contribute concurrent keys.
  This lower bound is not claimed sharp for intermediate p.
* Within the same envelope model the original 1-wrap optimal registry has
  n² credentials all live in the common core. At minimum enrollment the
  current wire-optimal schedule instead has peak 2n−1.

Illustration n=32, m=63: one-wrap baseline uses 1,024 registrations, peak
1,024 and 1,024 wrappers. Timed-cover wire-optimal schedule uses 63
registrations, peak 63 and 1,985 wrappers. Atomic alternative also uses
63 registrations but peak 1 and 32,768 wrappers. These are exact stated
model optima, not an unmeasured claim about puncturable or HIBE encryption.

## 3. Envelope and conditional security

A canonical signature from a designated uncompromised publisher binds
domain, authorized purpose, cohort, object ID, A and G, the registered
credential version IDs, every wrapper field and any payload bytes,
including unambiguous lengths. Its age is checked against trusted local
control if a legitimate operational API is involved; actual snapshot
security comes from secret availability rather than an untrusted header
timestamp. Return key only internally to a purpose-bound operation;
do not export a raw decapsulation oracle to the application agent or
keep plaintext/session keys in state if that state is meant to satisfy
the snapshot boundary. These are interface assumptions, not claims that
a generic HSM or service automatically implements them.

Economical OR encoding (not CMS-compatible): choose an anchor wrapper,
create independently fresh (c_i,P_i) from each credential's KEM, and
set the content key K=P_anchor. The anchor component is just c_anchor;
every other component is (c_i,P_i XOR K). The recipient decapsulates
one live credential and removes its mask if necessary.

For a fixed predeclared object with k selected covers, all k credential
lifetimes are within G, so legal adaptive snapshots never reveal a used
secret. Assume independent honest keys, PQ single-key IND-CPA KEM,
strongly unforgeable trusted publisher signatures, correctness, and
classical oracle I/O against QPT computation. Using the exact honest
signed-envelope table, reject an altered header or other off-table
message/signature pair and return the recorded nonchallenge result. A
first valid off-table pair gives a strong forgery (even on earlier
signed bytes); any legitimate discrepancy is bounded by the total
honest-wrapper failure probability. A target replay is outside the
CCA game for all recipients and times. This simulates the authenticated
nonchallenge API without needing the target credential secret. There is
no malicious-authoring oracle and no claim of public IND-CCA.

Switch each nonanchor component's pad to an independent uniformly
random one in both candidate-key worlds: k−1 changes per world. Each
uses one single-key KEM challenger; even other encapsulations under
this key can be simulated with public Encaps. The wrapped masks in
the intermediate worlds are independent uniform strings, so the sole
remaining candidate/header correlation is the anchor KEM. One more
challenge switches the anchor candidate. The acceptance-probability gap
is at most (2k−1) ε_KEM + 2 ε_sSUF + 2 ε_corr, where bounds are for the
corresponding simulation running times. An adaptive choice of target
among precommitted object templates admits a bound summing the KEM
terms over those templates by event partition, not a constant bound
in the realized branch count. Ciphertext/key lengths do not establish
a numerical advantage for the actual parameters. A hostile agent able
to call the legitimate target in its permitted window and copy the
result is outside the guarantee, by the correctness requirement.

## 4. Costs and practical barrier

Using FIPS ML-KEM-768 (1088-byte c, 1184-byte pk, 2400-byte dk, 32-byte
session key) and ML-DSA-65 (3309-byte signature), the economical envelope
uses exactly 1088k+32(k−1) cryptographic wrap bytes plus the same
signature, excluding directory signing, IDs, lengths, transport, or
encrypted payload. At n=32, minimum-enrollment wire optimum adds
1,076,320 per-corpus raw wrapper bytes against the single-wrapper
baseline, while saving 1,137,824 public-directory bytes and 2,306,400
secret-installation bytes per receiver. Peak live credential bytes
are 2,457,600 baseline versus 151,200 or 2,400 for the two timed choices.
These counts charge FIPS fixed encoded keys, not compact secret seeds
and re-expansion; they are constituent sizes, not benchmarks. Under a
fair joint-authentication comparator using RFC 9629/9936 AES Key Wrap of
a random shared 32-byte CEK for every recipient-info component,
a component has 1088+40 raw cryptographic bytes plus metadata, so the
same 961 extra components cost 1,084,008 bytes. RFC 3394 AES-KW
adds an 8-byte block. The proof above is for the direct XOR mask
construction with trusted signed envelope, not a novel proof for CMS.

**Provisioning impossibility.** Suppose a recipient's complete cloneable
state has already been exposed at time s<L, and then it must decrypt
offline at a promised later t with no new secret/hardware-protected
input (public timed inputs are permitted). An observer retains the state,
waits until the public inputs are available, and simulates the authorized
receiver until t. This obtains exactly its correctness success and is
incompatible with snapshot secrecy even without a second exposure.
A time check on a clone does not change this. For example, storing future
keys in a software vault decryptable from the snapshot falls into this
impossibility. A trusted provisioner outside the snapshot boundary,
just-in-time independent private input, or genuinely excluded secure
hardware is therefore essential. An agent already authorized to learn a
target key in-window can retain it; no envelope scheme prevents that
without a change in API or trust. No deployment is claimed.

## Primary comparisons

* [RFC 9629](https://www.rfc-editor.org/rfc/rfc9629.html),
  [RFC 9936](https://www.rfc-editor.org/rfc/rfc9936.html) and
  [RFC 3394](https://www.rfc-editor.org/rfc/rfc3394.html):
  independent per-recipient wrappers for a single CEK and normative
  ML-KEM suites. OR wrapping is old; our result is a time-exposure
  characterization and exact three-resource scheduling separation.
* [Time-Specific Encryption](https://eprint.iacr.org/2010/347): tagged
  time instants/bounded-time recipient keys; not a claim about when
  compromised devices physically possess credentials.
* [Canetti–Halevi–Katz](https://eprint.iacr.org/2003/083) and
  [Green–Miers](https://isi.jhu.edu/~mgreen/forward_sec.pdf): state
  derivation and arrival-dependent puncturing cover richer models
  than explicit independent contiguous keys. No dominance comparison.
* [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and
  [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final): component
  sizes, not validation of this research construction.

Exact priority for the safe-cover characterization and the joint
resource frontier is unestablished. No primitive improvement, public
CCA security, endpoint security, or production readiness is claimed.
