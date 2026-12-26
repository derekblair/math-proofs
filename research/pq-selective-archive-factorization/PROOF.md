# Exact bank retention for union-closed selective archives

This is a defensive model result extending the [complete-snapshot factorization](../pq-fixed-support-one-bank-equivalence/PROOF.md). It changes neither the standardized ML-KEM setup nor any primitive. It concerns which object mask is available under a specified synthetic disclosure rule. An observation boundary capable of enforcing selective visibility is **assumed**, not implemented or inferred from software hiding inside a full-receiver snapshot. Direct target key releases still disqualify freshness, and different generations never share masks or archive predicates.

## Legal-archive implication criterion

Fix a target object and one legal retirement trajectory in a generation. A disclosed event may be a grouped observation; its semantics specify which currently live supporting slots it reveals. Let ℒ contain the legal finite archives of events, include the empty archive and be closed under finite union. Let R_j(H) mean that archive H has at least one revealed supporting slot in bank j for the target. By definition R_j(H∪H')=R_j(H)∨R_j(H'). The old XOR bank model has its complete algebraic object mask available exactly when every R_j is true. This is an operational availability predicate in that model; it is not an assertion about actual raw transcript distributions.

Retaining banks J preserves that predicate on all legal archives if and only if, for every omitted j, at least one k∈J satisfies R_k(H) ⇒ R_j(H) for every H∈ℒ.
 
- Sufficiency is immediate by implication.
- For necessity, if no retained bank implies omitted j, for each k choose a legal H_k where R_k is true and R_j is false. The finite union of these legal choices reveals every retained mask but not j. If J is empty, the empty archive makes the vacuous retained conjunction true and the old nonempty one false.

The preorder here uses implication **on legal archives**, not on individual possible events. When all single events are legal archives and archives are otherwise unrestricted finite unions, the condition is equivalently inclusion of revealing-event sets. In general, one representative of every minimal implication equivalence class is necessary and sufficient, and a fixed retained set shared across multiple objects and allowed trajectories must hit all their minimal classes. Honest opens under the unchanged “all retained masks have a live support” rule give additional constraints at current cuts, independent of archive behavior.

Union closure is material. With elementary events a,b, a single-event budget permits only ∅,{a},{b}. Let the first two banks be exposed only by a and b respectively and the third never exposed. The conjunction of the first two is always false under this budget, as is the full conjunction, but neither of the first two predicates implies the third. The grouped replay also exercises legal archive families that contain nonsingleton atomic events rather than assuming all their constituents legal separately.

## Whole-bank visibility modes

The supports C_i are fixed and identical across banks, and the old rank-j retirement for each object erases that support in original bank j. As before, each coordinate's live banks form a suffix. At any cut a legal symbolic mode can reveal all live state for a prescribed subset of banks; any finite archive of such cuts/modes on the same trajectory is allowed. Let V_j be the set of mode labels that see bank j.

If every V_j is nonempty, the exact minimum universally retained subset is
```
J = { j : there is no k < j with V_k ⊆ V_j }.
```
For sufficiency, any earlier bank's live coordinate set is contained in any later bank's, so V_k⊆V_j implies the archival exposure of k implies that of j. Every omitted j is reached by following earlier such implications from some retained bank. The set contains bank 1, so the current all-live-support conjunction is unchanged for honest opens too.

For necessity, fix an object with nonempty support, start from a clean generation and let just that object take successive first, second, and later retirements. If mandatory j were omitted, every earlier bank k has a visibility mode seeing k but not j by minimality criterion; at the initial cut such an event reveals a supporting slot in k, not j. Every later bank k has an event after the j-th retirement but before the k-th, using a k-visible mode, also exposing k but not j. The union contradicts exact archive equivalence. This is a proof about symbolic availability states, not a recipe for access to a real system.

If some V_j is empty, the old complete mask is never available from these archives. Under the same unchanged all-live-support rule for honest opens, retain bank 1 and one invisible bank (bank 1 itself if invisible). One invisible is necessary since all visible retained masks could be observed on the clean cut, and bank 1 is necessary for the unchanged honest predicate by the same serial path. This is not a lower bound against unrelated independent consistency or policy checks. For q permitted modes with every bank visible in some mode, there can be at most min(r,2^q−1) mandatory banks: their nonempty visibility columns are distinct. This broad bound is attained by ordering distinct nonempty columns by decreasing cardinality, then repeating columns if necessary.

Nothing here removes authentication, authority checking, trusted erasure, clean enrollment, rollback, or generation assumptions. An open-time operation still returns only the object key. For the newly retained masks re-enroll in a fresh generation, with independent typed mask derivations and the same standard KEM/setup premise; do not migrate old published share material or change prior archived knowledge. No payload, active compromise, leakage, cryptographic-composability, performance, or priority claim beyond the stated grouped-archive model.

## Exact synthetic two-mode example

Let the two modes reveal alternating original bank indices, one for odd and one for even. Their visibility columns are alternating singletons, so exactly banks 1 and 2 are mandatory. An original object's public counter d still exists unchanged; its compressed rank is the number of retained indices at most d. All independently possible compressed count tuples are realized by some legal original tuple in this test model. The mode rules preserve their projection to retained banks.

Use the same 512 largest six-bit-support masks out of 12 coordinates. For each coordinate block B of size at most four, H is the union closure of projected supports. States after retaining the first two banks are pairs (a,b) of erased sets in H with b⊆a, omitting b=B (dead). Necessity follows from the suffix property; sufficiency follows by first choosing supports with rank two whose union is b, then adding rank-one supports to complete a. Compare pairs by componentwise inclusion. From a given state, each projected support S proposes (a∪S,b) and (a∪S,b∪S). Discard nonprogress and dead destinations, then keep inclusion-minimal positive successors among all proposals. Every actual cover is such a proposal because a monotone path has a first nonzero step. Conversely every minimal positive proposal is reachable: an object may require a rank-one intermediate, but if that intermediate makes nontrivial progress then the rank-two proposal is nonminimal. Histories reaching the same projected state therefore give the same covers. The replay confirms that each live slot can derive its prior canonical pad at a feasible lesser-authority state: only that coordinate remains, either in both banks when bank 1 is still live, or only in bank 2. A transient descent does not commit a retirement.

Cost is direct live cover graph E−V+1 words per block (one free parent per nonroot); no arbitrary auxiliary routing or hardware optimality. The exact subset partition DP fixes the least uncovered bit in the next block. The raw setup includes one ML-KEM-768 key/capsule (2,272 B), 512 32-byte helper words (16,384 B), and two times 820 sealed rows at 32 B for the same greedy tree as the [previous fixture](../pq-fixed-support-one-bank-equivalence/PROOF.md). This leaves the following block tradeoffs:
 
| Protected seed bytes | Direct routing words | Total raw public bytes |
| --- | ---: | ---: |
| 96 | 306 | 80,928 |
| 128 | 87 | 73,920 |
| 160 | 44 | 72,544 |
| 192 | 18 | 71,712 |

For the same 160-byte protected budget and same observation-mode rules, retaining all 31 banks in the earlier direct construction costs 3,604,512 B in those raw fields (31 banks times 820 rows plus the pinned 86,638 routing words and unchanged KEM/helpers). This compares the same model, not physical performance or a general security gain. Counter/authenticator/rollback and temporary state costs are excluded consistently.

Run `node replay.js`. It checks 65,536 grouped archive/set choices, 4,096 whole-mode/retention combinations over serial trajectories, the budget countermodel, and exact direct-layout accounting for 793 blocks and 42,860 nondead projected states. The tests are finite controls, not a Lean proof.
