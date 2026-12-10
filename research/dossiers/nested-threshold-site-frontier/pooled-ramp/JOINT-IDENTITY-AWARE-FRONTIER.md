# Joint exact identity-aware frontier: one-domain and all-online outages

Use the same four-domain model as the [identity-aware frontier](IDENTITY-AWARE-OUTAGE-FRONTIER.md): exactly 130 physical sites, at most one logical slot of each domain on a site, at most 63 slots per domain, and perfect privacy against an entire domain and up to 63 sites. Whole-domain failures remove only that domain's slots. The share size is not restricted in the lower bound. Recover after either one whole domain plus up to f physical losses, or after up to g physical losses with all domains available.

**Theorem.** For integers 0≤f≤41 and 0≤g≤64, the exact minimum number of logical slots is
```
M = max(A(f), 4g−4),
A(0)=130, A(1)=131, A(f)=127+3f for f≥2.
```
Either larger budget is impossible. Arbitrary nonlinear sharing schemes and arbitrary colocations are covered by the lower bound; all attaining placements are pair-only. The given construction uses at most six evaluations per slot, under one outer capsule in a matching framing. The **151-slot** layout at f=8 also tolerates **38** site outages with all domains available. At f=41, 250 slots guarantee g=63 and 252 slots guarantee g=64. These are availability and perfect-sharing results, not a new encryption primitive or endpoint-security claim.

## Necessary and sufficient physical coverage

For each pair, require at least 64+f distinct sites meeting the pair. For each triple, require at least 64+g distinct sites meeting it. Necessity of the pair test is as before. For the triple test, erase up to g sites meeting the triple; if its union initially contains at most 63+g sites, all surviving slots from that triple fit in 63 sites. The attacker can expose those sites and the entire complementary domain, learning a superset of everything the online decoder receives. This contradicts perfect privacy.

For sufficiency, independently run two sharing components on the same secret:
1. Use the characteristic-two pair-pad sharing in the linked identity-aware proof. A surviving triangle of domains recovers, even after f further losses. Each slot carries its three incident edge evaluations.
2. Choose four uniformly random field pads whose sum is S, one pad per triple. Each pad is independently shared by a Shamir threshold-64 polynomial indexed by the physical sites meeting its triple. Duplicate the evaluation across every domain slot of that triple at the site, with separate labels for different polynomials. A slot is in three triples. With all domains up and g losses, all four pads remain decodable by the triple coverage condition. A whole-domain exposure can give the attacker all three polynomials for triples containing that domain without changing privacy: those three pads are jointly uniform independently of S, and the fourth triple, excluding the exposed domain, reveals at most 63 distinct evaluation positions. Those positions are perfectly independent of its pad.

The two complete transcripts are independent conditional on S, and each conditional law is itself independent of S, proving perfect privacy simultaneously. Domain or site choices can be adaptive based on previously seen shares as long as the final exposure set respects the limits: on any fixed transcript path the observed-share likelihood is secret-independent, and adaptive choice probabilities on that path depend only on the same observations. The construction does not claim malicious-reply correctness, active or computational security of an enclosing protocol, or six-evaluation optimality.

## Lower bound

The pair tests imply M≥A(f) by the preceding identity-aware theorem. For the triple tests, a singleton site contributes to exactly three of the four triple unions, and any multi-domain site contributes to four. A site with s slots therefore contributes at most s+2. Summing all four triple coverages gives 4(64+g)≤M+260, or M≥4g−4. The domain caps imply M≤252 and hence g≤64; the pair bound gives f≤41.

## Attainment

First suppose M=A(f). The balanced placements from the pair theorem have at most 33 singleton sites in any domain for f=0 or 1. These rows therefore handle all g allowed by M≥4g−4. For f≥2 each domain's singleton count is 65−n_i, where the roster sizes are balanced. The triple omitting a domain hits every site except that domain's singletons. Thus the minimum triple coverage is 65+floor(M/4) and the triple constraints hold exactly when g≤1+floor(M/4), which is equivalent to M≥4g−4 for integer g.

Otherwise M=4g−4>A(f). Set n=M/4=g−1, use n slots per domain and 65−n singletons in each. The shared degree to fill is d=2n−65≥1, and n≤63. For the three opposite-edge pairings choose nonnegative integers x,y,z differing by at most one and summing to d. Put x double sites on each edge of the first pairing, y on each edge of the second, and z on each edge of the third. The resulting physical size is 4(65−n)+2d=130. Each triple omits exactly 65−n sites, so its coverage is 65+n=64+g. The least pair coverage is
```
2n−ceil((2n−65)/3) = floor((4n+65)/3) ≥ 64+f,
```
since M≥127+3f in this case. This proves the formula.

## Exact checks and cost

Verified all 2,730 feasible budget pairs: 27,300 pair/triple inequality checks, nonnegative integer placement and exact site counts. The theorem, rather than the finite checks, excludes the infeasible cases. For f=8/g=38 the existing 151-slot placement has four singleton counts (27,27,27,28) and hence least triple coverage 102. For f=8/g=39, 152 slots are necessary and sufficient. For f=41/g=64 use four 63-slot rosters, two singletons each, and overlap counts (21,20,20,20,20,21).

Six 32-byte symbols plus one 1088-byte ML-KEM-768 capsule and one 16-byte tag make 1,296 bytes per logical slot in a matched raw-framing illustration. The 151-slot 8/38 construction is 195,696 bytes before signatures and metadata. In contrast, the 151-slot three-evaluation pair-only protocol is 181,200 bytes but has no claimed 38-site all-online guarantee. Prior 163-slot wide-ramp comparison gives 8/12 and 185,331 explicit raw bytes. This construction improves the joint logical-position frontier, not necessarily byte cost for an unchanged all-online budget. It remains a written proof, not Lean verified or independently reviewed.
