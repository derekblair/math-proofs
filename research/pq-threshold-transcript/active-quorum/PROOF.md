# Active reconstruction for the whole-key quorum sketch

This extends the [whole-key replication/coset sketch](../quorum-sketch/QUORUM-SKETCH.md)
in a **synthetic authenticated-symbol channel**. It does not replace RSA,
ECC or ML-KEM, change FIPS 203, strengthen component security, or implement
a real cryptographic protocol. The results are an exact corruption/erasure
condition, a polynomial decoder for disjoint groups, and an optimal
header calculation within that restricted family.

## Channel and distance

There are m registered key groups and a fixed Reed–Solomon code of
dimension t, evaluated at m distinct nonzero points. The public sketch
is subtracted from received symbols to put the unknown genuine vector
on that code. Reporters' domain IDs and slot mappings cannot be forged.
Each participating domain reports a complete vector for every group
it holds. A faulty domain may choose its whole vector arbitrarily.
At most f participating domains may lie, and at most a domains are
absent. No responses can be invented for other identities. If an
implementation chooses to treat an incomplete reporter as absent,
its absence must count against the actual budget. Enrollment,
request-context binding, replay protection, API limitations, reliable
honest component decapsulation, and the trusted reconstruction
boundary are separate conditions. The public header is opaque here:
the reconstructor uses reported symbols rather than an independent
key or a cryptographic oracle for the hidden symbols.

For distinct code polynomials, differences occur at at least
d=m−t+1 group positions. If the sets of holders are G_i, the smallest
number of domain vectors that can differ is exactly
`D = min_{|I|=d} |union_{i in I} G_i|`.
The lower bound follows from the root bound. Equality, even for
polynomials with *different outputs at zero*, follows by choosing
their difference as the product of (X−x_i) over all t−1 positions
outside a minimizing I. This is nonzero at zero. Puncturing a
reported domain rather than an individual symbol is important:
one authority may be responsible for multiple positions.

Thus unique recovery of the output for every allowed transcript
is possible exactly when `2f+a<D`. For sufficiency, two explanations
agree on every shared honest responding domain; at most 2f+a domains
could differ. For necessity, split a minimum-weight difference into
one block of at most a erased domains and two blocks of at most f.
Build a joint view using one word's domain vector on its honest
position and the other word's vector where the first explanation is
faulty. Both explanations meet their budget and disagree at zero.
This indistinguishability is in the stated opaque channel only; it
does not say that one actual KEM ciphertext has two valid openings.
Equivalently, for named families of unavailable and corrupt domains,
each union E∪F₁∪F₂ must leave at least t distinct holder groups touched
by a shared honest domain. The worst cardinality condition follows
when all sets of the budgeted sizes are allowed.

## Polynomial decoder for disjoint, uneven replica counts

Let group i contain b_i distinct domains, with groups disjoint. In
this case D is the sum B_d of the d smallest b_i. From the r_i
reported symbols choose any most frequent value y_i with frequency
M_i. If no symbols arrived choose an arbitrary value. Define the
integer margin m_i=max(0,2M_i−r_i), with margin zero for an empty group.
For threshold z erase every group whose margin is at most z, and
run ordinary Reed–Solomon error/erasure decoding on the other groups.
Test finitely many thresholds (zero and distinct margins less than
the dth-smallest group size). Independently check the actual input's
erasure count and the proposed word's number of mismatching domain
reports before accepting; only a word within the stated budget can
pass. For m groups this is at most m+1 polynomial-time decodes. A
single Berlekamp–Welch solve per threshold suffices: take the largest
allowed error-locator degree; if a true word is in range, on the
correct points Q−fE has at least deg(Q)+1 zeros and hence vanishes.
Recover by polynomial division and check the distance.

To prove one threshold succeeds, write s_i=b_i−r_i for absent domains
and e_i for erroneous reports relative to the actual word. Integrate
the ordinary cost “erasures + twice errors” of each group over z in
[0,b_i]. It is b_i−m_i for a correct plurality and b_i+m_i for a
wrong plurality, and never exceeds 2e_i+s_i. For a strict plurality
this follows by substituting its frequency; when m_i=0 the true
answer has at most r_i/2 votes and 2e_i+s_i≥b_i.

Put B=b_(d), the dth-smallest group size. If every threshold failed
the standard strict decoding bound, its total cost would be at
least d. At threshold z remove from the count all groups with
b_i<z; those groups were automatically erased. The resulting cost
is at least d−#{i:b_i<z}. Integrating on [0,B] yields exactly B_d
as a lower bound. The same integral is at most the sum of the
per-group integrals on [0,b_i], thus at most 2f+a. This contradicts
the exact feasibility inequality. The argument attains domain
distance even when replica group sizes are heterogeneous; it does
not establish a polynomial decoder for arbitrary overlapping
holder sets.

## Header example and restricted optimality

Use n=24 available administrative domains in six disjoint groups
of four, t=4, f=3 dishonest or statically exposed domains, and a=5
unavailable domains (after categorizing silence as above).
The recovery distance is 4+4+4=12>2*3+5. Static exposure reveals at
most three group secrets, so it satisfies the previous ideal-symbol
privacy condition, with no extra group-opening rights and no
reconstruction or oracle feedback exposed to the adversary.
The conditional KEM privacy reduction remains that of the earlier
work. This new result only addresses correct reconstruction of a
genuine header, not a stronger confidentiality game, quantum oracle,
or adaptive key compromise.

Header bytes excluding authentication and routing:
6*1088+32*(6−4)=6,592, versus 26,752 for 24 singleton groups at the same
threshold and on the same accounting. The inputs count 1,088 bytes
per ML-KEM-768 ciphertext from [FIPS 203, Table 3](https://csrc.nist.gov/pubs/fips/203/final).
The storage tradeoff is four openly registered copies of each
whole component key across administrative failure domains, one per
domain. This is not a general 4-of-24 access structure, and not a
deployment or latency measurement.

Optimality under disjoint replication: t>=f+1=4 is necessary for
privacy when f=3, so using t=4 maximizes recovery distance for
any fixed m. For total domain count n=mq+r with 0<=r<m, the maximum
sum of the d smallest group sizes equals dq+max(0,r−(m−d)), reached
on balanced groups. If the dth-smallest size is <=q the sum is <=dq;
otherwise the m−d other groups each have size >=q+1, which gives the
second bound. With n=24, the maxima for m=4,5,6 are 6,9,12.
Thus six is the least number of encapsulations here. Seven or
more ciphertexts alone exceed the entire six-group header.

Classical antecedents include [Forney's GMD decoding](https://ntrs.nasa.gov/citations/19660059847)
and Reed–Solomon error-and-erasure decoding. The new analysis here
is the exact domain-correlated distance for this specific wrapper
and the uneven-replication decoding proof, not a priority claim
or a newly designed encryption primitive. `python3 replay.py`
runs a small-field symbol experiment using synthetic payloads only.
