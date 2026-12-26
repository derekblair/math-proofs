# Exact audited retention with bounded old shares and false receipts

A quorum of authenticated classical retirement receipts **does not** prove physical erasure. The theorem below computes what such receipts imply **conditional** on local irreversible erasure by honest signers and explicit independent budgets for already archived shares, false signers, and unavailable domains. It leaves standardized ML-KEM unchanged.

## Model

A bank has conventional fixed t-of-m threshold shares on m eligible isolated domains. The fresh key and each bank's threshold-sharing randomness are independent across banks. Correctness and privacy are ideal threshold properties: any t valid shares reconstruct, and each set of fewer than t shares is independent of the key. The decoder has no independent secret bank contribution. We assume ideal authentication of read-share correctness: an invalid domain response does not count as valid. This is stronger than merely having that same domain sign a response.

At most a distinct shares of the target bank have been archived before certification. Up to b eligible domains can lie about erasure, withhold either a valid read share or a receipt, or both. Up to e other domains can be unavailable; the bounds do not rely on overlap among these sets. An honest receipt binds the eligible signer’s identity, immutable bank and generation, and retirement action. An honest signer only issues it after becoming unable to derive that share, and cannot regain it by rollback, replay, or another local copy. Signed receipts may accumulate asynchronously: honest local loss of authority is irreversible, so it remains true when the quorum is assembled. After assembling q receipts from distinct eligible domains, the ideal adversarial view may include every residual share plus the at-most-a previously archived shares. Success means perfect confidentiality of an otherwise unexposed target key in that view. No condition permits archival of a previously revealed decoded target key.

Read liveness is required for an authorized read while the bank is live in a committed state, and receipt liveness is required once honest reachable domains are instructed to retire it. No read liveness claim while honest domains are midway through retirement; no receipt delivery-time claim; and no security claim if trusting local irreversible erase is inappropriate.

## Exact cutoff

Let Q be the q receipt identities and H the honest subset. Then at least max(0,q−b) of those identities have irreversibly retired their local share. For any archive set A of at most a identities, at least |H\A| ≥ max(0,q−a−b) of the original share positions are neither archived nor residual. Thus the adversary can recover at most

    m − max(0,q−a−b)

distinct shares. This count is tight in the stated abstract model: up to min(q,b) quorum identities may be false signers, and the archive may overlap as many of the remaining honest signer positions as its a-budget permits. The other shares can all be in residual state. Consequently the exact safe receipt threshold is q ≥ m−t+1+a+b. At or above it, fewer than t shares remain recoverable even after all residual-state disclosure, giving ideal information-theoretic secrecy. Below it, the accounting alone permits an authorized reconstructing set, so it cannot imply the guarantee.

The worst-case number of honest available domains is max(0,m−b−e): withholding and outage may be disjoint. Read liveness and receipt liveness are jointly possible exactly when t≤m−b−e and q≤m−b−e. Combining with safety yields

    m ≥ a + 3b + 2e + 1.

Necessity follows from t+q ≥ m+1+a+b and t+q ≤2(m−b−e). At or above the bound, choose t=q=m−b−e, which satisfies the inequalities. The sharing is standard Shamir over a sufficiently large field with independent per-bank randomness, not a new primitive.

With two old shares, no false or withholding domain, and one outage, the exact minimum is five lanes, with t=q=4. With two old shares, one possible false/withholding domain and one outage, the minimum is eight lanes with t=q=6. Six authenticated receipts in the latter case imply at least five true retirements; at most three residual plus two archived shares remain, below threshold six. Before retirement, a read can obtain six valid shares even when the outage and withholding are distinct. This is stronger than a fixed-one-domain passive snapshot promise but does not claim to expunge the two archived copies or handle arbitrary prior exposures.


### Nonuniform failure budgets

The same argument gives an exact impact bound for specified allowed-set families, without converting them to cardinalities. Let P range over live-availability loss sets (unavailable or withholding), and R over possible "retainers" (the union of old archived identities and false receipt signers). Require unconditional evidence soundness for every R and liveness for every P; a signed receipt does not reveal which fault scenario occurred. A signer set Q is safe exactly when \(|Q\setminus R|\ge m-t+1\) for every R. This acceptance family is upward closed. For a loss set P, some safe reachable Q exists if and only if the complete reachable set \(S\setminus P\) is safe, equivalently \(t> |P\cup R|\) for every R. Together with read liveness, a threshold exists precisely when

    1 + max_{P,R}|P∪R| ≤ t ≤ m − max_P |P|.

This characterization allows nonuniform quorums and correlated identity restrictions represented in the two separate families; it does not assume a known current P when judging a certificate. For example, if only three designated share lanes can contain either the two-loss sets or three-retainer sets, then the maximum union is three, not five. Six total lanes with t=4 work, using signed receipts from the three unaffected lanes; a policy treating failures of the same cardinalities as arbitrary anywhere would require eight lanes. The identity restriction is an added trust assumption, not a defense against its failure.

## Scoped exact routing comparison

Use the same synthetic 512 largest weight-six supports on 12 coordinates, with 31 retirement actions per coordinate, disjoint within-domain route blocks, and frozen coordinate-wide placements. Their exact single-resident block costs c(B)=E_B−V_B+1 follow from the union-closed routing theorem. Allocate across nine potential domains at common cap K resident 32-byte words/domain. In the case (a,b,e)=(2,1,1), eight eligible copies are optimal: every coordinate needs at least eight by the theorem, and one can delete excess ninth copies without increasing routing or memory by greatest-fiber projection monotonicity from the preceding threshold optimization. Reprovision the ordinary shares on chosen placements. With one omitted domain per coordinate, enumerate nine omission masks partitioning the 12 coordinates (some empty). For each domain, optimize the sum of c(B) over partitions of the remaining coordinates into at most K disjoint local blocks.

| Protected words/domain K | Exact extra wrapped words | Exact public routing bytes | All-nine placement routing bytes |
|--:|--:|--:|--:|
|1|48,593,779,028,386|1,555,000,928,908,352|3,982,813,285,765,824|
|2|6,815,881,572|218,108,210,304|1,750,812,920,064|
|3|28,030,534|896,977,088|1,958,131,008|
|4|1,181,288|37,801,216|60,100,992|
|5|165,210|5,286,720|24,951,744|
|6|40,320|1,290,240|1,658,880|
|7|31,680|1,013,760|1,382,400|
|8|23,040|737,280|1,105,920|
|9|14,400|460,800|829,440|
|10|5,760|184,320|552,960|
|11|0|0|276,480|
|12|0|0|0|

At five words/domain the protected cap is 160 B/domain or 1,440 B across the nine domains. The exact public routing reduction is 4.72-fold. At equal read threshold t=6 the all-nine comparator requires q=7 receipts, also within its honest-available budget; it can instead set t=7,q=6. Neither option affects immutable routing counts. Both meet the same audited security and availability goals; neither benchmark includes payload share rows, provisioning per domain, KEM wire fields, authentication keys/signatures, receipt ledger, transport or scratch.

For K≥6 the exact fixture bound is 960·max(0,96−9K) wrapped words: every nonempty block B costs at least 960(|B|−1), with equality for singleton and pair blocks, checked on all 4,095 fixture blocks. Summing over 96 coordinate appearances and at most 9K blocks gives the bound. Omit one or two coordinates per lane with those omissions jointly partitioning the 12 coordinates, leaving loads of ten or eleven, and use just pairs and singletons to attain it. In the separate no-false-signer example with six candidate domains and five copies per coordinate, K=5 allows a balanced placement of ten coordinates per domain into five pairs, exactly 28,800 wrapped words (921,600 B) versus 519,828 (16,634,496 B) for full six-domain placement. This different fault budget is not an apples-to-apples bandwidth ratio against the nine-domain design.

## Exact controls and related work

Run node verify.js. It reconstructs the projected block costs through direct inclusion tests and dense multichain counts, enumerates all 27,644,437 partitions of the coordinate subsets, and checks all 4,211,825 nine-or-fewer-block omission patterns up to permutation, independently of the omission subset DP. It also replays 698,026 archived/false-signer unions, 349,524 availability pairs, all 3,024 bounded parameter triples for m≤9, 1,312 exact F11 Vandermonde share-subset rank checks, and 2,000 small explicit tests of the nonuniform quorum criterion.

[Shamir's primary technical report](https://dspace.mit.edu/entities/publication/91c51bfc-5678-409c-80c5-44ce8fcdbadf) supplies threshold sharing. [Bartusek and Raizes, IACR 2024/736](https://eprint.iacr.org/2024/736) study **actual quantum certified deletion** for secret sharing, with dealer-verifiable destruction of quantum shares. [Katz and Sela, IACR 2024/1596](https://eprint.iacr.org/2024/1596) give publicly verifiable certified deletion of quantum shares under post-quantum assumptions. Our authenticated classical receipts instead certify who made a declaration, **not physical deletion**; trusted honest erase/nonrollback behavior is an explicit model assumption. Likewise [Broadbent and Islam](https://eprint.iacr.org/2020/1423) give quantum encryption with certified deletion, a distinct security primitive. The comparison does not claim to achieve those notions, use their hardware, or subsume adaptive quantum deletion. [NIST SP 800-88 Rev. 2](https://csrc.nist.gov/pubs/sp/800/88/r2/final) is distinct media-sanitization guidance, not proof that an endpoint operating under this model actually erased data. [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final) and [NIST SP 800-227](https://csrc.nist.gov/pubs/sp/800/227/final) cover unchanged ML-KEM primitives and usage. The new scoped claim is the exact authenticated-ideal-erasure quorum tradeoff plus a joint placement and route-table optimum. No priority, deployed erasure, endpoint security, or cryptographic-strength claim.
