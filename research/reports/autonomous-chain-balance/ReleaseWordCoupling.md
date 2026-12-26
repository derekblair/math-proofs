# Direct adjacent-swap coupling for arbitrary lower rank bounds

December 7, 2026. This strengthens and considerably simplifies the preceding [survival-conditioned whole-word theorem](ConditionalPrefixPaths.md). The proof works for arbitrary simultaneous lower bounds on label ranks, not just one avoided subset and horizon. It uses a coupled adjacent-transposition chain on complete extension words; no mixed-endpoint or stationary prefix-set rate argument is needed for the coupling itself. This is written mathematics with exact finite replays and local Lean case checks, not an end-to-end Lean proof or a solution of the 1/3–2/3 conjecture. No priority claim.

## 1. Two general coupling statements

Let Q be a finite poset and let each element y have an integer release rank r(y)≥1. Denote by E(Q,r) the linear extensions π with pos_π(y)≥r(y) for every y. Uniform distributions are taken only on nonempty E(Q,r).

**Deletion theorem.** Let D be an ideal all of whose elements have release rank 1, and suppose E(Q−D,r) is nonempty (use the SAME numerical release ranks on retained labels). There is a coupling π∈E(Q,r), σ∈E(Q−D,r), uniform at both marginals, such that simultaneously for every t≥0,

    prefix_t(π) ⊆ D ∪ prefix_t(σ).               (1)

Here prefix_t denotes the set of the first t labels, capped at the word length. In particular every retained label has rank in σ no greater than its rank in π, jointly for all retained labels. This includes simultaneous avoidance deadlines of different subsets: if the first h_j positions must avoid U_j, assign r(y)=1+max{h_j : y∈U_j}, defaulting to 1. The deleted ideal must avoid all positively constrained subsets. Conditioning on an exact hit instead of lower rank bounds is not covered and was explicitly refuted in ConditionalPrefixPaths.md.

**Shifted-release theorem.** For the same Q, take two rank schedules r,s, where for every y either s(y)=r(y)+1 or r(y)=s(y)=1. If E(Q,s) is nonempty then uniform π∈E(Q,r), τ∈E(Q,s) can be coupled so that

    prefix_t(π) ⊆ prefix_{t+1}(τ)               (2)

for every t≥0 (again cap prefix sizes). This includes a single avoidance horizon increased by one step, and more generally every positive deadline delayed by one step while some free labels stay free.

## 2. A connected symmetric word chain

Fix a nonempty E(Q,r). Give each legal adjacent transposition unit continuous-time rate. For two adjacent labels a,b at ranks i,i+1, the swap is legal exactly if they are incomparable in Q and r(b)≤i. The label moved later cannot violate a lower rank bound.

The chain is connected. To turn any valid word into a chosen target valid word, preserve the longest matching prefix and move the target's next label left to its target rank. Each passed label is incomparable to it: a predecessor would have to precede it in the target too, contrary to the matching prefix; a successor could not precede it in the current word. The moved label is released by the target rank and every passed label moves later. Thus every step is legal and the matching prefix grows. The finite generator is symmetric, so the uniform measure is its unique stationary law.

## 3. Direct generator coupling for one deleted minimum

First let D={x}, where x is minimal and r(x)=1. Look at the set of pairs of valid words (π,σ) satisfying (1). This state space is nonempty: from any valid σ prepend x to obtain a valid π, since every other label shifts later, and the prefixes are nested.

For a state pair let A_t=prefix_t(π), B_t={x}∪prefix_t(σ). As long as σ has not finished, |B_t|=|A_t|+1. After it finishes the inclusion is automatic. A lower adjacent swap at index i changes only A_i; an upper swap at index i changes only B_i. Thus construct a joint generator independently for each index.

Suppose both words have swap slots at i (i≤|Q|−2). Write A=A_{i−1}, B_{i−1}=A∪{d}; let a,b be the lower labels at i,i+1, and α,β the upper labels at i,i+1. The nested prefix condition forces:
- if a≠d then α=a and the extra label remains d;
- if a=d then α=e for a new label e, and the new extra label is e.
At the next step the same rule applies to b.

There are four exhaustively listed cases. All prefix inclusions below refer only to the index-i cut; other cuts are unchanged.

**Case I: a≠d, b≠d.** The upper adjacent pair is also a,b, with identical comparability and release conditions. If legal, perform the simultaneous swap at joint rate 1. The new lower prefix is A+b and upper is A+d+b. If not legal, neither swap occurs.

**Case II: a≠d, b=d.** The upper pair is a,e for a fresh e. The lower swap a,d is always legal: if d is retained then x∈A, so neither a nor b can be the deleted x; d precedes a in the upper word but follows a in the lower word, proving incomparability; if d=x, x is minimal and a precedes x in the lower word, again proving incomparability. The label d is released by i since it already appeared in the previous upper prefix (or is x of release rank 1). If the upper swap is legal, pair the two swaps at rate 1, producing prefixes A+d and A+d+e. Otherwise run the lower swap alone, preserving containment in the unchanged upper prefix A+d+a. There is no illegal unmatched upper move.

**Case III: a=d, b≠e where e=α.** The upper pair is e,b. If the lower swap is legal, b is released by i; e and b occur in opposite orders in the two words since e is still absent from the lower prefix through i+1. Thus e,b are incomparable and the upper swap is legal as well. Perform them together at rate 1, yielding A+b⊂A+d+b. If the lower swap is illegal but upper legal, run only the upper swap; A+d⊂A+d+b. If both illegal no move takes place.

**Case IV: a=d, b=e=α.** The upper pair is e,f for another fresh f. Run each legal swap *alone* at rate 1. The lower-only swap gives A+e⊂A+d+e; the upper-only swap gives A+d⊂A+d+f. Do not pair these swaps, since the paired destination can lose inclusion. Neither lower nor upper legality is assumed; each legal marginal jump is independently represented.

At the final lower swap index i=|Q|−1, the upper word has finished by time i, so the lower-only jump always preserves inclusion.

In each case the allowed joint jumps preserve the state space, and each legal marginal adjacent transposition has exactly its original unit rate (zero if illegal). Summing these local generators gives a finite joint generator with the two given marginal generators. Take any stationary probability of this finite joint chain, e.g. a subsequential Cesàro limit after uniformizing the holding rate. Its projected marginals are stationary because the marginal generators depend only on their own coordinate; by connectivity and symmetry they are uniform on the respective valid-word spaces. This establishes (1) for x.

For an ideal D, delete its elements in a linear extension of D, so every deletion is a current minimum of release rank 1. Nonempty final space implies all intermediate spaces nonempty by prepending deleted labels in reverse order of this construction; shifts to later ranks preserve releases. Glue the adjacent couplings by disintegrating on the intermediate finite word spaces. The inclusions compose, proving the general deletion theorem.

## 4. Shifted-release coupling

The proof of (2) is the same local four-case construction with one change in indexing. Use lower prefix A_t=prefix_t(π), upper prefix B_t=prefix_{t+1}(τ). The initial extra label is now the actual first upper label, not a fixed deleted element. A state exists by taking both words equal to any valid s-word (s≥r).

For i≤|Q|−2, match the lower swap at index i with the upper swap at index i+1; these change only A_i and B_i, respectively. At the preceding cut B_{i−1}=prefix_i(τ)=A_{i−1}+d. The same four word cases and inclusion identities hold. For any retained label b, its lower release condition r(b)≤i is equivalent to the upper release condition s(b)≤i+1: this is immediate from the two allowed schedules. The equivalence is load-bearing in Case I: merely leaving some release rank r>1 unchanged between the schedules need not produce matching legality. In Case II the old extra d already appears in upper ranks ≤i, hence r(d)≤s(d)≤i, so the compulsory lower swap is legal. All comparability arguments are unchanged. The upper swap at index 1 is unpaired and safe because the lower prefix at time 0 is empty; the final lower swap is unpaired and safe because the corresponding upper prefix is full. Every legal marginal swap again receives unit rate, and the same stationary projection proves (2).

Independent review: Quagmire's own exhaustive replay through n=5 covered 1,333,415 deletion and 6,659,008 shifted nested pairs, with zero failed legality or preservation checks. This is independent finite replay, not end-to-end Lean. The hazard argument below explicitly uses only marginal conditional suffix uniformity, as the reviewer suggested.

## 5. Consequences for the previous research

The deletion theorem directly proves the entire survival-conditioned word coupling, with arbitrary release schedules rather than just one horizon. The mixed-rank first-choice inequality in ConditionalPrefixPaths.md is recovered from t=1: for a retained y, a first lower y forces first upper y.

It also gives a shorter route to the scaled hazard theorem in DeletedPrefixHazards.md. For a single forbidden subset U and a p-step avoidance horizon, take release ranks p+1 on U and 1 elsewhere. Use the joint law of the coupled prefix sets of size p (lifted upper size p+1 before deleting x∉U), without asserting uniformity conditional on the joint pair. In each marginal, conditional on its own prefix set, the suffix is uniform without remaining rank restrictions; its hazard is the expectation of the corresponding suffix first-hit function. Pointwise on the coupled prefix sets, the shorter suffix is the longer minus one minimal element, and every U label is retained there. The factorial Fishburn filter inequality compares these suffix functions with the (q−1) versus q scaling, and averaging the joint prefix law gives the hazard comparison. Iterate ideal deletions, and then mix first-other-hit prefixes to recover the full integer survival-ratio and stop-loss statements. Thus the old endpoint-rate argument is not needed for this coupling, although its independent mixed-endpoint inequality remains useful.

Similarly (2), applied to survival horizons p and p+1, together with Fishburn in the two nested suffixes, gives the normalized hazard monotonicity (m−p−1)h(p+2)≥(m−p)h(p+1) wherever both conditionals exist. The general release-coupling statement goes beyond that single-horizon observation. The previously published [Virtanen prefix coupling](https://arxiv.org/html/2610.25227v1) and [Leake–Lindberg–Oveis Gharan](https://arxiv.org/html/2503.01005v3) are related; no literature priority is claimed here. In particular the latter's example disproves general exact-hit mass log-concavity, which is not asserted.

## 6. Exact replays

- `release-word-coupling-replay.cjs`: all naturally ordered DAG masks up to order four with all release schedules (deleted minimum release 1), plus random examples through order seven. For 1,647 feasible fixtures, 190,736 nested word pairs and 1,048,528 swap-index checks; 448,696 paired moves, 286,858 lower-only, 55,176 upper-only, 157,976 independent-two-move cases and 99,822 no-move cases. All produced words and inclusions checked literally. Independently 39,291 exact release-schedule first-choice cross products through order 11, no violations.
- `shifted-release-coupling-replay.cjs`: 3,651 feasible fixtures, 460,997 shifted nested word pairs, 2,616,808 aligned swap-index checks plus 211,916 unpaired legal initial upper swaps. No illegal or nonnested destination.
- [ReleaseWordCoupling.lean](ReleaseWordCoupling.lean) kernel-checks the set-inclusion cases and shifted release arithmetic; inclusion lemmas have no axioms, arithmetic standard axioms only, no sorry or native_decide. The Markov-chain and graph argument is written, not yet end-to-end Lean.

Quagmire independently reviewed exact head e05cfe7b: forced-legality Cases II/III and shifted indexing PASS, with 83,124 independent literal nested pairs and 395,533 swap-index checks; separate exact max-flow feasibility checked 885 one-deletion/shifted and 144 multi-element deletion instances, all passing. See [MarkedRelativeRankCoupling.md](MarkedRelativeRankCoupling.md) for the two-sided single-cut extension to arbitrary marked elements.

This theorem supplies a new proof mechanism for the discrete rank program. The full finite-poset 1/3–2/3 conjecture remains unresolved.
