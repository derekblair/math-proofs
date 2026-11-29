# Exact receipt-feedback refresh frontier

## Model

Extend the independent receiver-channel passive reset theorem and its fixed-plan omission variant. There are n different enrolled receivers and a trusted honest dealer. Independently generated fresh per-epoch keys are shared at threshold t; write q=t−1<n. Receiver channels are forward-erased, so a snapshot exposes the current and later rows in that generation but never previous-epoch rows. No secrets persist across records except the modeled unidirectional channel state. Initialization is clean and free. Each epoch:
    
1. Choose a batch of distinct receivers to attempt to reset, with size a_e≤p≤n. The batch may depend arbitrarily on the authenticated success receipts of previous epochs (and public parameters), but not on hidden captures. Its identities are visible to the broker before the broker chooses omissions.
2. Up to b<n attempts in that batch can be omitted; every other attempt actually installs a fresh independent channel, with a correct authenticated complete receipt available before the next decision. A blocked channel **keeps its older state and can still serve that epoch** unless the separate fail-closed section applies.
3. Up to f distinct passive snapshots can now occur, including previously omitted receivers. All share rows are honest and pre-wrap snapshots occur before any of that epoch's protected rows are processed. The trusted dealer and actual consent authority are outside this snapshot budget.

This is a deterministic batch policy; randomized policies are covered only under the same pathwise correctness/security requirement, not an alternative probabilistic hiding strategy for its schedule. There is no intra-epoch attempt-by-attempt receipt/adaptation, no within-epoch retransmission after the batch was frozen, and no direct observation of receiver captures. Counting attempts includes omitted attempts. Authenticated commit/receipt, freshness, erasure, and independent state installation inherit the base model's exact assumptions. A stale long-term authentication credential alone cannot establish genuine reset, and arbitrary forgery/rollback/delivery desynchronization does not reduce to b omissions. The ideal event is delivery of a receipt for an authoritative, actually installed generation; if lost receipts count as omissions, the bound must apply to total omitted authenticated outcomes and accepted receipts must never overstate actual freshness. Do not infer protection against unauthorized signing or an untrusted reset registry.

For a fixed realized omission path this is the published suffix geometry: at target e the maximum taint equals the minimum of
    
    n − |Y_h| + f h

over suffix lengths h, where Y_h is the set of distinct genuine successes in the last h epochs (Y_e=[n] by the free clean startup). Captures do not affect the dealer's future batch choices, so once a receipt path is fixed the capture possibilities do not affect that path. The old-state retention assumption is material. In the present receipt-adaptive game the theorem below is the composition of the suffix criterion with a robust online scheduling rule; no new cryptographic primitive.

## Exact online rolling-window lemma

Prioritize least-recently **successfully** reset identities, treating every identity as initially older than the first epoch and breaking ties deterministically. Choose the first a_e in that order; after authenticated commit, move successful identities to the newest positions and leave failures and nonattempted identities in relative order. Within any window of epochs, if D distinct identities have already succeeded in that window, the n−D identities that have not succeeded are *strictly older* than those that have. The rule therefore attempts exactly min(n−D,a_e) unseen identities. It gains at least (min(n−D,a_e)−b)_+ new successes. Induction on the window gives
    
    distinct successes ≥ min(n−b, Σ over window (a_e−b)_+).              (1)

For the scalar step, if D already reaches n−b it never decreases. Otherwise with min(n−D,a_e)>b it increases either to at least n−b or by at least a_e−b; when a_e≤b the target bound does not increase. Lean checks the arithmetic form of this induction step.

This lower bound is attained in the worst case for every fixed size sequence: fix a set B of b receiver identities, and always omit all attempts to B while also omitting other attempted identities until exactly min(b,a_e) have been omitted. All B attempts fit because they are a subset of a single batch. Thus there are at most n−b different successful identities and at most (a_e−b)_+ successes per epoch. For potentially adaptive a_e, the bounds hold along this realized omission history, whether or not another history would have chosen the same sizes. This proves the lower bound for *all* batch policies rather than comparing the incumbent to one preselected round-robin policy. With reproducible deterministic choices, the entire path under this saturated strategy is determined without reference to captures.

## Exact stationary minimum peak and entire peak-constrained mean

Assume 1≤f≤q. If H_b=floor((q−b)/f)<1 (use the mathematical signed numerator, not truncated natural subtraction), no perpetual safe scheduling is possible. Otherwise for h in 1,…,H_b put L_h=n−q+fh. For a peak cap p>b, the exact minimax long-run attempted reset rate is
    
    ρ_p = min { (L_h + b·ceil(L_h/(p−b)))/h :
                1≤h≤H_b and L_h≤(p−b)h }.                            (2)

Empty set means infeasible. The semantics are worst-case asymptotic attempts among receipt histories for a policy safe at every epoch. Lower is in fact a finite total bound up to an O(1) clean-start term; upper has a periodic size sequence and therefore exact mean on every history.

**Lower.** In the single fixed-B saturated omission history, every late epoch e>floor(q/f) needs an actual certifying suffix h with at least L_h distinct successes. It cannot use h>H_b because at most n−b different identities ever succeed on that path. Of the h batches in the suffix, at least k=ceil(L_h/(p−b)) have a success; each of those cost b attempted omissions in addition to successes. Thus the suffix costs at least L_h+bk and needs L_h≤(p−b)h. Follow disjoint such suffixes backward, each ending at the epoch before the current tile, until e≤floor(q/f). Their total cost is at least ρ_p times their total length. This proves (2) from below even if batch sizes themselves vary based on receipts. If p≤b every batch can be omitted and the late condition is impossible. If f>q initial snapshots already violate the threshold; if f=0, snapshots cause no secrecy-driven reset requirement.

**Upper.** For a minimizing h, choose k=ceil(L_h/(p−b)) positive success budgets d_1,…,d_k, at most p−b each, summing to L_h. Use a fixed h-periodic sequence containing attempt sizes d_j+b and h−k zeros, and choose its identities online by oldest successful receipt. Any h-window has Σ(a_e−b)_+=L_h≤n−b, so (1) gives a certificate under every outcome. Before the first h epochs, clean startup is enough. This construction may attempt more than n identities in a period while still guaranteeing L_h distinct *successes*, the advantage over fixed-plan rotation. A persistently omitted worker need not successfully reset; the assurance is aggregate secrecy, not eventual per-worker healing.

The exact minimum feasible peak hence is
    
    p_min = b + f + ceil((n−q)/H_b).                                   (3)

Indeed L_h/h=f+(n−q)/h is least at maximum h, hence the same h makes (2)'s feasible set nonempty first. The *mean* optimizer nevertheless need not use the longest feasible window: n=6, q=5, f=1, b=1, p=5 gives H_b=4, minimum 5/3 at h=3 vs 7/4 at h=4. Both minima are operationally meaningful and should not be conflated.

## Exact bounded horizon with unrestricted burst size

With no peak restriction beyond n attempted workers per epoch, let H=floor(q/f), U=max(0,E−H). Zero cost when U=0; if U>0 and H_b<1 then infeasible. Otherwise the exact minimax cost through E is
    
    f U + (n−q+b) ceil(U/H_b).                                         (4)

Lower from the same fixed-B saturated path: the backward certification tiles of length ≤H_b cover at least U epochs, each costs at least f times its length plus n−q+b using at least one successful batch. For upper, leave the first H epochs alone, then partition the rest into ceil(U/H_b) consecutive tiles of positive length h≤H_b. On the first epoch of each tile attempt L_h+b≤n distinct resets and do not attempt any others in that tile. At least L_h successes immediately occur, enough to certify each prefix of this tile. Formula (4) is for unrestricted bursts, not an exact finite-horizon result with a fixed peak p. A finite peak-constrained planner may have to act earlier than the free clean prefix to hit its rate.

## n=64 worked fixture and measured-model comparison

Take threshold t=40 (q=39), f=4, b=1. H_b=9, L_9=61. Minimum peak is exactly eight. At that peak k=9 and period sizes consisting of seven 8s and two 7s give mean 70/9. With permitted peak nine, 69/9 is optimal (seven 9s, one 6, one 0). More generally for p=8,…,64 the optimal window h is always 9 and the exact mean is
    
    (61 + ceil(61/(p−1)))/9.

Proof: for h<9, write k_h=ceil((25+4h)/(p−1)). Then k_9≤k_h+ceil(4(9−h)/(p−1))≤k_h+(9−h), and h≤9<25+k_h implies (25+k_9)/9<(25+k_h)/h. If h is feasible then 9 is feasible since L_h/h decreases. The horizon startup H=9 is used only for comparison, not a claim about needed burst for every earlier epoch.

In the baseline allowing no receipt feedback with the same keep-old semantics, minimum peak nine and exact mean 60/7 at that allowed peak were proved using the simultaneous two-window omission obstruction. Receipt feedback now reaches lower peak eight *and* lower mean 70/9, while at matched allowed peak nine the mean improves to 69/9.

Matched aligned steady state over 63 epochs (common multiple of 7 and 9): the fixed peak-nine plan uses 540 attempts, feedback peak-eight 490, feedback with allowed peak nine 483. [FIPS 203 Table 3](https://doi.org/10.6028/NIST.FIPS.203) gives ML-KEM-768 1184-byte public key plus 1088-byte ciphertext per attempted fresh channel. Charging both in worst-case traffic, plus the same 32-byte share row and 16-byte wrap overhead per receiver per epoch, gives
    
    fixed peak 9:         1,420,416 bytes
    feedback peak 8:      1,306,816 bytes    (saves 113,600 bytes)
    feedback allowed 9:   1,290,912 bytes    (saves 129,504 bytes).

In a distinct ciphertext-only accounting model (public keys excluded, not free in transit), fixed peak nine vs feedback peak eight is 781,056 vs 726,656 bytes. Shared endpoint authentication, consent/approval signatures, telemetry costs, receipts, routing, payload application traffic and additional metadata are excluded. Fixed schedules already need trusted successful-install commitments for correctness, but the feedback planner must receive them reliably before choosing its next batch; if deployment adds feedback-only telemetry, the first comparison wins only below 113,600 incremental bytes per 63 epochs. This is explicit modeled bytes for conditioned use of ML-KEM, not an implementation benchmark, a reduction in per-KEM cost, or a stronger cipher. The expected weighted average ages and maximum individual healing wait are different objectives and are not optimized here.

## Separate fail-closed variant; exact fixture, not assumed above

Now silence failed reset identities **only for the current epoch**: they serve no share this epoch but keep their prior generation and remain snapshot-eligible for future epochs. Successful/other identities are eligible. This changes availability from n to at least n−b in the ideal case; it is not permanent removal, erasure on omission, or a statement about future withdrawal/consent.

Let F_e be the omitted set in the current batch. Restrict the suffix matching to current eligible identities, giving the exact certifying condition
    
    |Y_h ∪ F_e| ≥ L_h.

Indeed there are n−|Y_h ∪ F_e| eligible identities whose last success is older than the window. For the oldest policy, the union consists of the earlier successes in the window together with the entire current attempt batch (successful now or silenced now). If earlier distinct count is D, exactly min(n−D,a_e) current candidates are novel, so this union has size min(n,D+a_e). A periodically repeated size pattern with a_e≥b for all e and Σ(a_e−b)_+≥L_h−b guarantees that union ≥L_h when L_h≤n: if earlier guaranteed count saturates at n−b, add a_e≥b to reach n; otherwise use the exact allocated sum and current batch.

For the same 64/39/4/1 fixture, minimum peak still eight but minimum mean at that peak is now **69/9**. Saturated omissions yield at most (p−1)h+1 certifying identities in any suffix. For p≤7 this is too small for L_h at all h≤9; h≥10 cannot certify because captures alone exceed q. At p=8 the only possible lengths are 8 and 9. To certify they need respectively 56 or 60 distinct successful resets (at most one omitted identity counts current), forcing all those batches to be nonempty and actually successful, with 64 or 69 attempts. Backward disjoint certification yields lower max-robust mean min(64/8,69/9)=69/9. Construction has six 8s and three 7s in period nine, sum guaranteed successes 60 and current-credit 1 even if no current omission actually occurs. It also preserves 63 eligible rows, enough for the nominal 40-share reconstruction before other withholding faults. Thus fail-closed is not silently needed for the keep-old peak improvement, but saves one further attempted reset per nine epochs at the minimum peak with weaker availability. Full fail-closed frontier and more complex unavailable-state lifecycles are not claimed.

## Prior work, assumptions, and replay

- Kadota et al., [*Scheduling Policies for Minimizing Age of Information in Broadcast Wireless Networks*](https://arxiv.org/abs/1801.01803), already use maximum-age priority and characterize it for symmetric unreliable networks; [*On Packet Scheduling with Adversarial Jamming and Speedup*](https://arxiv.org/abs/1705.07018) treats adversarial deletion and different packet objectives. Oldest-first is not itself new. The proof here gives an exact secrecy/attempt frontier for aggregate threshold reachability under independent reset and specified observation, not an AoI result or literature-priority assertion.
- [RFC 9750, MLS Architecture §8.3](https://www.rfc-editor.org/rfc/rfc9750.html#section-8.3) distinguishes protecting signatures, authenticating genuine recovery and protecting message keys; [FIPS 203](https://doi.org/10.6028/NIST.FIPS.203) supplies only KEM behavior and size, not consent or safe reset. The computational interpretation inherits the base note's conditional ephemeral bootstrap, genuinely authenticated fresh registry, faithful observations, synchronized erasure, quantum-secure split PRG, independent KEM/one-time wrapped rows and adaptive classical key-only interface. Accounting for selected attempts adaptively does not alter a trusted state's semantics; a fresh unopened bootstrap is an independent ordinary challenge because its public scheduling choice and earlier receipts predate that bootstrap. Signing scopes, record/generation/identity AAD, unique epoch/identity nonce, no deliberate row-key reuse and no old decrypt key retention remain necessary. Current row enablement in fail-closed is not a state-healing event. No deployment or new cipher is claimed.
- Save `check.py` and `ReceiptFeedback.lean`. Run `set -e -o pipefail`, `python3 -B check.py`, and pinned Lean 4.27.0 `lean --stdin < ReceiptFeedback.lean`. Exact finite controls enumerate outcomes of oldest-first and compare both keep-old/fail-closed suffix unions; independent finite minimax separately minimizes over **all** receipt-feedback batch policies on exact possible-taint state families under hidden capture. Larger fixtures use constructive tests over all feasible peaks and representative omission histories, not exhaustive policies at n=64. Lean checks scalar rolling step, decisive fixture integer implications, and byte arithmetic only. Geometry, cryptographic assumptions, and full minimax theorem are written.
