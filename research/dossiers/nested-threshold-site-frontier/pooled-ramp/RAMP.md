# Pooled local ramps beat the nested 163-capsule frontier

The 163 result in [GENERIC.md](../GENERIC.md) ruled out smaller *nested independent ordinary-threshold* layouts, not other encodings. For the same 130 physical-site cap and four credential domains, a joint linear sharing construction needs **160 capsules**, with 104 selected local replies and identical ideal availability and passive snapshot policy. This is an explicit sharing-space result, not a new KEM, and its straightforward passive computational reduction loses more than the prior layout's reduction. Independence here refers to endpoint credentials, not to four distinct cryptographic assumptions.

## Site topology and local ranks

Each domain has 40 slots. For every domain pair create five pair-exclusive physical sites; all six batches disjoint. Add 25 private singleton slots per domain. This gives 130 physical sites carrying 160 slots. A physical snapshot sees all colocated credentials, while a whole-domain event acts solely on that domain's own slots. Require perfect privacy for one full domain disclosure plus any 63 physical snapshots, and exact recovery after one domain outage plus any six physical outages. Their labels are arbitrary, potentially chosen adaptively using observed classical outputs.

Work over F=GF(2^256), with subfield K=GF(2^8), which exists since 8 divides 256. Pick 40 distinct site points in K in each local roster. Encode two signal values a_i,b_i as coefficients of X^33,X^34 of a degree-at-most-34 polynomial. Its coefficients 0..32 are independent uniform F masks, freshly chosen independently across all four domains. Any t observed evaluations expose exactly r(t)=max(0,min(2,t−33)) independent linear measurements of (a_i,b_i), with a measurement basis over K. Indeed, for t<=35, the full Vandermonde has row rank t, its first 33 columns have rank min(t,33), and the quotient by the low-degree mask image gives the stated t−33 (clamped at zero). For t>=35 all coefficients, hence the two signals, are recoverable; any additional values are deterministic linear combinations of 35 independent rows. The conditional full observed vector is uniform on the affine coset of the mask image specified by those projected signal measurements. No local rank assumption requires choosing particular interpolation sites.

## Explicit global map (no random public setup)

Pick nine F elements alpha_0,…,alpha_8 linearly independent over K, e.g. members of a fixed K-basis of F (extension degree 32). Over F define the K-linearized polynomial L(X)=Σ_{j=0}^4 z_j X^(256^j). Choose z uniformly on the affine slice L(alpha_0)=S for secret field element S. Domain i receives two evaluations on its allocated pair from alpha_1,…,alpha_8. Because the local quotient measurements above have coefficients in K, every linear measurement of a signal pair is L(beta) for beta the same K-linear combination of the corresponding alpha elements. K-independence of measurement rows across domains implies K-independence of the resulting beta values. The additional alpha_0 is independent of them.

For five K-independent beta values, the square Moore matrix of L evaluations in z is invertible: if a nonzero L vanishes on five independent values, K-linearity gives at least 256^5 distinct roots, exceeding degree at most 256^4. Therefore any up to five independent evaluation rows are independent by extending them to five using the same field. Five quotient measurements recover z, thus S. Any at most four quotient measurements together with alpha_0 give independent rows, so the quotient values are jointly uniform for each fixed S. Conditional on the observed quotient, independent local masks fill the cosets uniformly, establishing exact privacy for the full observed vector, not just quotient statistics.

## Verify required cuts

For recovery, after one family is absent, each remaining domain loses <=6 local slots and therefore gives at least one signal measurement. At most one gives only one: two domains cannot both lose six unless all six unavailable sites belong to their intersection, which has size five. Thus at least five independent measurements are present. One may request exactly 34 replies from a worst-available domain and 35 from each other, 104 total, assuming absent labels have been identified; querying unknown unavailable members and retries is not counted.

For privacy, generously give the whole disclosed domain both measurements. Of the three others, a domain giving rank 2 needs at least 35 exposed sites, and another rank 1 needs at least 34; their union needs >=35+34−5=64 sites. Three rank-1 domains need >=102−15=87 sites because the sum of their pair overlaps is 15. Hence the other three give at most two measurements combined, total at most four. An adversary using no whole-domain disclosure may be upper bounded by adding one. This fixed-view equality is also adaptive in a classical read interface: any full query/answer transcript determines its exposed labels, and its probability is the fixed-view marginal times the adversary's choices along that path; by induction this also preserves conditional quantum state for a QPT observer with a classical interface. No coherent share queries, stale histories, actual compromised MPC, challenge receiver snapshots, active CCA or malicious endpoint behavior.

## Tight within the two-signal, sixth-outage local-ramp subclass

Allow arbitrary overlaps and sizes n_i>=7 in this *specific* global-rank-5 model with two signal dimensions per family and n_i−7 independently masked local low coefficients, so 1/2 signal measurements require n_i−6/n_i−5 observed slots. If a pair of low-size rosters (n_i,n_j<=68) has overlap s_ij, privacy requires

    s_ij <= n_i+n_j−75.

Indeed one entire other domain gives two measurements, and an additional rank-2/rank-1 pair gives at least five total independent measurements and full recovery. Minimum needed physical snapshots for these two local quotas is their sum minus min(s_ij,quota1,quota2); because each quota is at most 63, the minimum must be >=64, giving the cap. If exactly one n_i>=69, the other three pair sums each >=75 imply >=113 total positions among those three, hence M>=182; if exactly two are high their total plus the low pair is >=213, and three highs already give >=207. In any putative M<=159 layout all are therefore low. Summing the six pair caps gives total pair incidence O<=3M−450, while every site's occupancy a contributes binom(a,2)>=a−1 and thus O>=M−130. Consequently M>=160. This counting optimality does not extend to arbitrary local ramps or general linear sharing. Availability in this subclass also forces pair overlaps <=5 (six common outages in surviving pair leave total rank at most four), but this is not needed in the lower bound.

## Wire comparison and limitations

At 1,088 bytes for an ML-KEM-768 ciphertext ([NIST FIPS 203](https://csrc.nist.gov/pubs/fips/203/final))
plus one 32-byte protected field symbol per slot, the accounting is 179,200
raw bytes instead of 182,560 for the 163-slot nested layout. This
saves 3,360 bytes (about 1.84%) in matched framing. Neither figure
includes authentication tags, headers, key distribution, unavailable
replies or retries. This is not an operation-time benchmark. A single
native ML-KEM ciphertext is much smaller and does not provide the
site/domain policy by itself.

The mathematical statement is about ideal linear sharing and specified
classical read and erasure interfaces. The KEM envelope remains a
separate computational assumption and protocol question. Further,
the straightforward passive reduction for the pooled layout has a
worse loss than the prior nested layout. Lower wire cost is not evidence
of stronger concrete security. No new KEM, active/CCA guarantee,
implementation, deployment, or arbitrary-class optimality is claimed.

Moore matrices and rank-metric techniques are established; see
[Silva and Kschischang](https://arxiv.org/abs/0809.3546).
The contribution here is the exact four-domain access design,
its comparison and its scoped lower bound. No priority claim is made.

## Verification

Independent review checked the ideal field/quotient construction,
site cuts, and scoped optimum. Run `python3 profiles.py` to
replay the exact 7,707 read-cut profiles and 67 outage profiles.
Run `lake env lean /absolute/path/to/SiteRanks.lean` from Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612 with Lean 4.34.1 for the
finite-set and rank-count implications. The full field construction
and protocol are not end-to-end Lean.
