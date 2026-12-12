# Exact key-copy vs. bundle-count tradeoffs for one- and two-exclusion batches

## Model and why it differs from ordinary recipient-by-recipient wrapping

A trusted sender serves n enrolled devices. Each device i holds a set A_i of
at most s distinct, independently sampled symmetric label seeds. This is a
static, single administrative epoch: seed provisioning is finished before the
untrusted agent can request deliveries, and there is no recipient-side
interaction, rekey, or fresh per-object public-key setup. Device secrets are
confined to their device envelopes. An authoritative, authenticated policy
chooses which enrolled devices may receive each object. The sender, not the
requesting agent, applies this policy. Recipients and labels are not hidden.
Active denial of service is out of scope.

Each object j has its own fresh content key. A label bundle is a single
symmetric seal carrying identified records for some object keys; every holder
of that label can recover every record in that bundle. The object body is
sealed separately once. Let B_j be the labels under which the content key of
object j is placed. Count k distinct used label bundles, irrespective of
their size, and b = max_j |B_j| repeated content-key records for an object.
We neither shard a bundle nor count body encryption, provisioning traffic,
or bytes from a label alias as bundles. In this abstraction a single giant
bundle is not a single object record; k and b are separate resources.

For revoked set R_j the exact access condition is
A_i ∩ B_j ≠ ∅ iff i ∉ R_j. Each allowed device needs to decrypt alone. Any
coalition of excluded devices can combine all their label seeds, but the
union contains no label in B_j. Nothing in this model protects against an
allowed device handing out its authorized plaintext or a legitimately
authorized agent forwarding it, nor against a malicious provisioning sender
or gate. A later compromise of an allowed device with retained seeds defeats
the static-epoch past-content claim. Thus this is a bound in a deliberately
black-box independent-label model, not a lower bound on cryptography.

## The exact three-budget theorem for one revoked recipient

Suppose each of the n one-exclusion policies appears among the objects;
repetitions are permitted. For integers s,b,k≥0 and n≥2, a correct solution
exists iff there are a≤s and c≤b with a+c≤k and binomial(a+c,a)≥n.

For the lower bound, take one object for each possible excluded i and write
B_i for that object's label set. Replace A_i by its intersection with the
k used labels. Then A_i ∩ B_i = ∅, but A_i ∩ B_j ≠ ∅ whenever i≠j. Draw a
uniform permutation of the k labels and let E_i be that all A_i labels come
before all B_i labels. Each event has probability 1/binomial(|A_i|+|B_i|,
|A_i|), because the relative order on the union is uniform. The events for i
and j cannot both occur: choose x∈A_i∩B_j and y∈A_j∩B_i; E_i requires x<y,
whereas E_j requires y<x. Sum the probabilities and use the largest
permitted binomial denominator. This is the classical Bollobás set-pairs
argument, not claimed as novel combinatorics. It also yields the additive
budget bound sum_i 1/binomial(a_i+c_i,a_i)≤1 for heterogeneous per-row caps.

For the upper bound take distinct a-subsets A_i of an (a+c)-element universe.
Let B_i be the complement of A_i. Any distinct a-subset A_h has at least one
point outside A_i, giving exact access, and repeated appearances of a
policy use different object keys with the same labeling. This proves all
three budgets simultaneously, not just worst-case per-object replication.

At n=16 and s=b=3, fewer than six used bundles allow at most binomial(5,2)=10
devices, while six allow twenty. For a 64-object batch with all 16 patterns
present, six label bundle seals and 192 key records suffice, vs 960 records
for independent per-device wrapping (15 recipients × 64 objects). There are
48 seed provisioning records, with one unbatched recipient KEM per device
(16 total), as in the prior trusted per-device batch model. With 32-byte
keys and ML-KEM-768's 1,088-byte encapsulation, the fixed-field illustration
is 25,088 vs 48,128 bytes, including per-device KEM ciphertexts and the term
48×32 on the group side, but excluding body ciphertext, public keys, AEAD
nonces/tags, signatures, IDs, framing and provisioning reuse. This is not a
wire-format benchmark or a public-key setup reduction.

## Exactly two revoked devices: a sharp 10-to-11 threshold at s=3

Suppose every pair of excluded devices must be supported without changing
these holdings. Then no A_i may be covered by the union of two other
holdings; otherwise for that pair no label held by i can be used. This is
also sufficient: take all labels outside the excluded pair's union.

Call a label private if exactly one device holds it. Let p be the number of
devices with some private label. Distinct such devices have distinct private
labels, so choose and delete one of their private labels each. Every other
device has at most three labels and no private label in the original family.
Any such device with at most two labels would be covered by at most two
other devices, one chosen for each label (and extended to two distinct
devices if necessary, since n≥3). Hence it holds exactly three labels. If
one of its label pairs also occurs at a different device, that device plus
any other holder of the third label cover the triple, again possibly
extending a single covering device to a pair. Thus every pair in each
remaining triple is globally unique, and
  n ≤ p + floor(binomial(k−p,2)/3).

For k≤10 one can pad with unused labels to k=10. Enumerating p from 0 to 10
gives upper bound 15. For k=11 and p≥1 this expression is at most 16.
For k=11 and p=0, 18 triples would occupy 54 of 55 pairs. The remaining
leave graph would have one edge, impossible since all vertices start with
even degree 10 and every triple used removes degree 2 at its vertices.
So k=11 allows at most 17 devices. The explicit seventeen triples in
verify.py share at most one label per pair of devices, so any two other
devices meet a target triple in at most two of its labels altogether.
This attains 17 and also gives a 16-device construction by deleting one
triple. Thus the minimum k is exactly 11 for either n=16 or n=17 under
the s=3 budget and all two-exclusion policies. When the same provisioning
also serves one-exclusion policies, the same example suffices without
rekey. Exact subset search checks that at most five key copies per object
suffice for every one- and two-exclusion policy in both explicit instances;
the next section proves that this worst-case of five is optimal in the full 11-label model. Since a concrete
64-object batch cannot contain all 120 distinct two-exclusion policies at
n=16, do not apply the global eleven-active-bundle lower bound to an
arbitrary individual 64-object batch.

## At the minimum 11-label budget, five key copies is necessary

This strengthens the previous construction to an exact two-exclusion
tradeoff: n=16 or 17, s=3, k=11, and b=5. The upper bound is the explicit
witness as tested above. For the lower bound first show that **all** holdings
in a putatively better solution are triples with pairwise disjoint pairs.

When n=17, the private-label upper bound above forces p=0. When n=16,
p≥2 gives fewer than 16 by the same formula. If n=16 and p=1, the 15
remaining triples would occupy all 45 pairs on the other 10 points
exactly once, which is impossible: each point starts with odd degree 9
and a triple at that point occupies two pairs. Thus p=0 here as well.

The unused pairs form a simple even-degree graph, since the complete graph
on 11 labels has degree 10 at each label and each triple removes two
incident edges. It has 55−3n edges. For n=17 there are four edges, so it is
a 4-cycle up to relabeling. For n=16 there are seven edges. Decompose an
even-degree graph into edge-disjoint simple cycles by removing one simple
cycle at a time; the only possible partitions of seven into cycle lengths
are (7) and (3,4). A triangle and a 4-cycle can share zero, one, or two
vertices; if they share two, those are nonadjacent on the 4-cycle because
the triangle includes their edge. They cannot share three, since the
4-cycle contains edges between three chosen vertices. These give the four
specified leave types. Isolated vertices complete the 11-point universe.

The remaining edges must decompose exactly into triangles. Two fully
independent replay generators enumerate all such labelled decompositions
for each representative leave. Both branch on exactly one remaining edge
and every viable triangle covering it; therefore at every node each
completion continues on exactly one branch. The C++ verifier chooses an
edge with minimum currently possible triangles and tests each allowed
four-label subset directly. The Python verifier uses the fixed highest
edge and independently tests removing enough labels from the full allowed
set. Every pair of excluded devices leaves at least five labels available,
so all covers of size below four can be extended to size four; it suffices
to test four. Each surviving enrolment configuration would need a valid
four-label cover for **every** excluded pair.

| n | Leave, up to point relabeling | Exact labelled covers | Designs admitting b=4 for all pairs |
|---|---|---:|---:|
| 17 | 4-cycle | 15,120 | 0 |
| 16 | 7-cycle | 1,680 | 0 |
| 16 | disjoint triangle and 4-cycle | 1,296 | 0 |
| 16 | triangle and 4-cycle sharing one vertex | 2,160 | 0 |
| 16 | triangle and 4-cycle sharing two vertices | 2,160 | 0 |

These are 22,416 exact labelled configurations, not isomorphism-class
counts. For context, [Demirkale, Donovan and Grannell, Table
1](https://arxiv.org/abs/1708.07646) reports the two isomorphism classes of
maximum partial triple systems on 11 points (our n=17 case). The replay
does not assume their census or quotient by relabeling beyond normalizing
the fixed leave. Its result does not preclude b=4 at a larger label budget
or with a dynamic scheme.

## Conditional confidentiality and autonomous request boundary

For a fixed excluded coalition R and a fixed challenge object, consider a
quantum polynomial-time adversary with classical observations and control
of the untrusted requesting agent, plus retained seed contents from devices
in R. Use trusted ideal provisioning first: challenge-key records occur
only in bundles whose independently sampled seed is unavailable to R, by
the exact access condition. Choose two equal-length challenge messages.
A hybrid replaces each copy of the uniform challenge-object key in its
unexposed label bundle by an independent dummy value. In each hybrid the
reduction knows the object key and all simulated records and can generate
the challenge body and all other bundles while using a quantum-adversary
symmetric IND-CPA challenger for the selected label bundle. Lengths,
record positions and the policy remain unchanged; associated data and unique
nonces are fixed according to the primitive's requirements. After all
copies have been replaced, the challenge body key is independent uniform
and IND-CPA of the body encryption gives confidentiality. This gives the
sum of b wrapper advantages plus one body advantage, with all other object
keys even known if the corresponding transcript can be simulated. A
real provisioning mechanism must separately simulate ideal private
delivery against the chosen quantum model. A classical-interface quantum
KEM-DEM provisioning assumption can be substituted with its own independent
multi-device hybrid; it is not proved here. This is not a proof for quantum
queries to the gate, chosen-ciphertext receivers, adaptive corruptions,
post-compromise security, forward secrecy, or revocation of an object
delivered before a device became excluded.

Separately, the exact access relation shows a request that proposes a
different recipient cannot cause a denied output *if* the trusted sender
uses only the authoritative policy and agent-visible handles remain
unforgeable and correctly bound. It does not show that a plaintext exposed
to the correct recipient remains out of their agent's context, or that
a buggy or compromised policy oracle picks the right recipients. Possible
policies can be tested deterministically without any keys or external
service; verify.py exercises both allowed completions and denied channels.

## Primary comparison and verification limits

- [NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) standardizes
  ML-KEM and specifies ciphertext sizes. ML-KEM establishes a shared
  secret, while the theorem limits post-provisioning static bundle layout;
  it changes neither the KEM nor its assumptions or security level.
- [RFC 9420](https://www.rfc-editor.org/rfc/rfc9420.html) describes MLS
  stateful dynamic group updates, including removals and epoch keys. Those
  interactions and state transitions lie outside these lower bounds.
- [Signal ML-KEM Braid](https://signal.org/docs/specifications/mlkembraid/)
  provides a sparse, continuous two-party key agreement for FS/PCS, not
  fixed independent label cover; the static scheme offers neither claim.
- [Anastos et al., The Cost of Maintaining Keys in Dynamic
  Groups](https://opencryptology.org/2024/1097/versions/20260428T172000Z.pdf)
  also uses Bollobás on a different dynamic-group cost (keys destroyed plus
  Cover), while [Austrin and Kreitz](https://kreitz.se/scbounds/) analyze
  general subset-cover systems, including key derivation. Cover-free
  families are established combinatorics; this note applies them to exact
  simultaneous budgets for a noninteractive classified-data batch. No
  claim of publication priority or a new encryption primitive.

Run the stdlib-only Python verification and Lean 4 witness from the
repository Mathlib environment. Lean checks the finite 17-row cover-free
witness, not the general two lower bounds or the computational security
hybrid. No solver, oracle, real cryptographic key, or live service is
required to replay.
