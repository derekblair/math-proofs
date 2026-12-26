# Exact threshold retirement with four isolated domains

For the fixed-placement, disjoint-block, single-source resident-seed model below, with availability after any one domain erasure and privacy against passive inspection of any one fixed domain, the optimum for the matched synthetic fixture at three protected 32-byte seeds per domain is 626,052 wrapped words, or 20,033,664 extra public routing bytes. Full four-domain share placement at the same per-domain cap uses 870,280,448 extra public routing bytes (43.4 times as much). ML-KEM itself is unchanged.

## Model and threshold support

Each coordinate has 31 banks and one fixed eligible domain set for all its banks. Each domain handles its coordinates in disjoint blocks, with at most K protected resident words overall at full availability. The within-block model is the [preceding union-closed, one-resident, single-source model](../pq-union-closed-retirement-routing/PROOF.md): fixed capability labels, irreversible routing, immutable authenticated public records, arbitrary auxiliaries with no multi-source combiners, and a free-edge forest. Domains do not share route seeds, frozen secret state, or authority. A combiner knows authenticated metadata and receives scoped contributions from available domains; it holds no independent bank secret. An authorized read must be possible in a committed consistent state after any one domain is unavailable. One fixed domain's passive view of the relevant history, plus public metadata, cannot disclose a fresh bank key in the ideal share model. The outage is a read erasure, not a Byzantine reply or a guarantee of atomic retirement progress during a partition.

More generally, if any f fixed-domain views cannot determine a fresh key and any e unavailable domains must leave it reconstructible, each bank needs at least f+e+1 eligible domains. Otherwise remove up to e eligible domains, leaving at most f usable views; correctness lets that coalition reconstruct using its views and public data, contradicting privacy. This uses that noneligible domains and the combiner contribute no independent hidden bank data. At equality use ordinary degree-f Shamir over a field with enough distinct nonzero evaluation points. For f=e=1, use three of the four domains for each key, with an independent uniform slope per bank. Each share is uniform for each fixed key; any surviving pair reconstructs. Identical logic allows the fixed passive exposure and read erasure to affect different domains.

## Projection monotonicity allows optimal pruning

Deleting coordinates never increases the exact single-resident cost. For a union-closed retired family F and projection π_P onto kept slot labels, each projected x has a greatest feasible lift L_x, the union of all full feasible sets projecting to x. If x⊆y, then L_x∪L_y projects to y, so L_x⊆L_y. For each live projected cover x⋖y, take an original Hasse path from L_x to L_y. This path is live since its projection ends at a live label. Relabel the original route graph via π_P and use vertex L_x as the canonical representative of x. This preserves its charged edge count and free forest, and may create auxiliary aliases; these are allowed by the previous exact minor theorem. The projected minimum therefore does not exceed the former cost. If a whole block disappears delete it entirely. Thus one can prune every extra eligible copy in the frozen coordinate placement without increasing wraps or resident words and reprovision the ordinary 2-of-3 shares. Exact three-copy placement is optimal within the model.

## Compute the joint placement and block optimum

Let U be the 12 coordinates. Three-of-four placement partitions U into four labeled omission sets O_1,…,O_4, possibly empty. Domain j carries U\O_j. Let c(B) be the previous exact single-resident cycle rank E_B−V_B+1 for the projected block B. Define A_k(S) as the least sum of c(B) for a partition of S into at most k disjoint blocks. The least-coordinate block recurrence gives A_k(S). The overall optimum is the minimum of Σ_j A_K(U\O_j) over all four omission sets partitioning U. The cost bounds add because there is no cross-domain seed reuse; the ordinary threshold scheme realizes the chosen placement. This is not an unrestricted entropy lower bound or an optimum over arbitrary jointly encoded states.

Take the 512 largest weight-six masks on 12 coordinates and 31 retirements per coordinate (32 progress counts). Count one 32-byte resident word per block and one extra public 32-byte word per routed wrap. Full placement means every bank has a share on all four domains and each domain optimizes its full local layout.

| Per-domain cap K | Exact wrapped words | Exact extra public routing bytes | Full-placement words |
|--:|--:|--:|--:|
|1|4,769,502,372,036|152,624,075,905,152|55,316,851,191,192|
|2|221,557,964|7,089,854,848|24,316,846,112|
|3|626,052|20,033,664|27,196,264|
|4|137,868|4,411,776|834,736|
|5|15,360|491,520|346,552|
|6|11,520|368,640|23,040|
|7|7,680|245,760|19,200|
|8|3,840|122,880|15,360|
|9|0|0|11,520|

At K=3 one optimum omits {0,1,2}, {3,4,5}, {6,7,8}, {9,10,11} in the respective domains and uses three triples per domain. At K=2 a restriction to equal nine-coordinate loads raises the optimum to 222,296,012 wraps, so equal loads are not generally optimal. At K≥9 exact routing cost stays zero. Only extra route words are charged: neither side includes underlying bank share rows, public KEM fields, per-domain provisioning, metadata, authentication and rollback, scratch, network fetches, or the trusted combiner. No assertion of one KEM exchange spanning these isolated domains without existing confidential provisioning. With per-domain cap K, the 4K seed words count protected capacity; these are synthetic coordinates, not actual tenants.

## Replay and prior art

Run node verify.js. The replay recomputes the 4,095 projected block costs by explicit inclusion tests and dense inclusion recurrences and exhaustively enumerates all 27,644,437 set partitions of all coordinate subsets and 700,075 omission patterns up to domain-label permutation. It also checks maximum-fiber lift monotonicity for all union-closed families on at most four slots and exact small-field threshold interpolation/singleton controls. The check is finite mathematics, not deployed cryptography or Lean.

[Shamir's original threshold sharing](https://dspace.mit.edu/entities/publication/91c51bfc-5678-409c-80c5-44ce8fcdbadf) gives the ideal share algebra. [Crampton et al.](https://arxiv.org/abs/1608.08386) study cryptographic information-flow tree partitions, and [Backendal, Günther and Paterson](https://eprint.iacr.org/2022/1209) study puncturable key wrapping. The scoped new contribution is greatest-fiber monotonicity under coupled retirement routing plus the joint frozen placement/within-domain optimum. No priority claim across all related literature. [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and [NIST SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) remain the native ML-KEM and usage references.

Real use would require authenticated clean provisioning, joint hiding of unexposed shares, scoped typed authenticated routes, genuine erasure, coherent committed states, and a trusted combiner that never grants raw shares or authorization the caller lacks. Previous snapshots retain then-live authority; privacy does not hold after exposures of different domains are accumulated for the same key, or after legitimate release of the target. No new cryptographic reduction for active or quantum endpoints, no secret recovery, no new KEM, no measured deployment, and no assertion of superiority to ML-KEM, RSA, or ECC.
