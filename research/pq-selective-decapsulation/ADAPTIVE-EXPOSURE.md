# Adaptive classical key reveals from the static selective-decapsulation QROM bound

The committed-list QROM restriction was already removed by the shadow-cell proof. This addendum deals with a different issue: selecting **which component keys to expose** adaptively. It proves a black-box reduction to that static exposure game with an explicit combinatorial loss. Nothing changes the combiner, ciphertext layout, or earlier ideal-field helper bounds.

Predecessors: [adaptive-query QROM proof](ADAPTIVE-QROM.md) and [base construction](COMBINER.md).

## Exact chronology and premises

Take the unchanged real experiment of the static theorem: n independent genuine component keypairs, the same honest combined challenge and full canonical ciphertext, quantum access to the independent public combiner oracle, and adaptive **postchallenge classical** combined decapsulation on other canonical transcripts and any authorized t-profile. The challenge transcript is excluded under every profile. Fix a parameter f<t≤n. In the static game a designated set F of f component indexes is chosen before key generation. The static adversary later receives all full secret keys in F (not just challenge session outputs). It can choose when to use or internally disclose those secrets. **Honest setup, challenge and decoder behavior are not modified by which indexes comprise F.** All component states that the adaptive interface reveals must already be among the genuine static exposed keys. No state mutation, active Byzantine responses, reset, leakage outside these keys, or adaptive changes to parameters/canonical parsing are part of the reveal.

The adaptive adversary A gets public setup/challenge as usual and may request the full secret key of any component, after seeing prior outcomes and quantum workspace measurements, but the requests themselves are classical and at most f distinct indexes may be requested. Repeats of one index may return the same key and do not consume distinct budget. The base static packet hands B its exposure keys with the challenge, so the unconditional lift here allows reveals **from that handoff onward**. Earlier public oracle access is still forwarded unchanged. If one separately specifies and proves a static variant that gives full F keys on initial setup, the same argument handles correspondingly early reveals. This does not infer early availability from a static experiment which gives only eventual keys. In all cases no prechallenge combined-decapsulation or coherent revelation is introduced. It is important that the exposure flags are not visible to A before it asks, and do not alter oracle responses, availability, or challenge generation.

## Reduction and exact bias identity

Let M=binom(n,f). Before any setup choose F uniformly among all f-subsets. A static adversary B holds the F secrets once supplied by its challenger and runs A internally, forwarding actual separate-domain public quantum oracle queries and classical combined-decapsulation queries exactly. Never let A inspect all of F or its labels. On a requested index in F, return its genuine full key; on a first request outside F, terminate with an independent fair bit.

If A completes and produces its measured classical output bit without an early abort, let R be its genuinely requested distinct set. Pad R to exactly f distinct indexes by choosing unused indexes in a fixed public order. The padding runs **after** the output is defined and never queries or uses the padding keys. If F equals this padded set, return A's bit; otherwise return an independent fair bit.

Fix the challenge branch b and consider a complete reference run of the adaptive game, without exposing F to A at all. Sample F independently. For every F containing all requested indices in this reference run, the simulation has the same distribution as that reference run up to each reveal and final check. More formally, condition on common genuine setup and fixed oracle function. Both processes apply the same quantum/classical instruments until A requests an out-of-F key; product distributions on the same classical histories agree up to that event. One can couple the matching outcomes without ever copying a quantum state or measuring a quantum hash input. Measuring a completed bit and making the padding choice occur in a classical portion of the interface. F is independent of the complete **reference** run, not generally of all observations conditioned on a simulated run's survival.

Exactly one guessed F matches the padded set of this full reference path. For this F, no early abort can occur and B's bit equals A's bit. Every other F either stops at the first illegal simulated reveal or fails the last equality check; both contribute a fair bit and hence zero centered bias. This is true for every completed reference run and independently for each challenge branch (the branches can have different adaptive path distributions). Writing p_A,b and p_B,b for output-one probabilities:
```
p_B,b = 1/2 + (p_A,b − 1/2)/M,
p_B,1 − p_B,0 = (p_A,1 − p_A,0)/M.
```
Exact scaling also holds for absolute difference-of-output-probabilities advantage. It is not obtained by saying A's advantage conditioned on any arbitrary nonabort event is unchanged. Accepting merely whenever R⊆F weights different complete paths differently: the inclusion probability is binom(n−|R|,f−|R|)/M, which depends on the actual number selected. The synthetic negative check exhibits identical challenge-branch reference output biases and unequal biases from that incorrect reduction. Padding fixes this without new exposure.

Uniform sampling can be exact with ordinary expected-time rejection sampling. With a strict polynomial runtime requirement, uniformly choose an integer candidate in [0,2^ceil(log₂ M)) and retry at most L predetermined times, outputting a fair bit on sampling failure. Unrank the successful uniform f-subset in polynomial time. Sampling succeeds with branch-independent probability a≥1−2^(−L) (a=1 when M is a power of two, including M=1), so the exact advantage scaling becomes a/M. No conditioning on an event affected by A is introduced. Ordinary formal claims can use the ideal uniform choice or explicitly keep the factor.

## Quantitative bound, including heterogeneous ingredients

The prior static theorem holds for each fixed exposed roster F; the adaptive wrapper B_F for that fixed roster is a legal static adversary. If S_F bounds its static advantage, then even if selection of F is not itself an adversary input to a conventionally stated static challenger,
```
Adv_adapt ≤ Σ_{F: |F|=f} S_F,
```
since the bias of uniform B is the average of the fixed-F biases. A common bound S gives the simpler binom(n,f) S. If q_H,q_D are the same query caps, let E be the common QROM error (E_0+E_1 in the predecessor), δ the uniform summed correctness error, and ε_i a common upper bound on the component-game reductions for ingredient i across fixed exposure sets not containing i. Then
```
Adv_adapt ≤ binom(n,f) (2δ + E)
            + 2 binom(n−1,f) Σ_i ε_i.
```
Each component i is strong in exactly binom(n−1,f) static guesses, since exposed F omits i. This improves the count for the component terms versus multiplying an all-n worst bound by M. It does not claim independence of losses or a tighter adaptive security reduction. At n=4,f=1, the common terms get factor 4 and each uniform ingredient contribution is counted 3 times (before the original factor 2). A probability upper bound can always be capped at 1. Large f may make the bound uninformative even if the static theorem is useful.

**Optional smaller known actual cap.** If A always requests ≤r0≤f distinct keys but one deliberately uses a fixed static f budget for a comparison, simply allowing R⊆F has probability p_r=binom(n−r,f−r)/M for r=|R|. One can accept an already surviving run with independent probability p_r0/p_r≤1, otherwise return fair. This exactly rescales advantage by p_r0 instead of 1/M, because p_r decreases with r. If a smaller static budget r0 is usable with the same security theorem, uniform guessing of a padded r0-set is another option. These are black-box guessing tradeoffs, not claims of adaptive reductions without losses.

## What was verified

Lean checks pad existence, the exact f-subset count, singleton match, the signed weighted path-mass identity including arbitrary path-dependent padding, and the per-ingredient heterogeneous count. It uses only standard axioms. The quantum-instrument and CCA chronology argument is written, not formally mechanized. Exact Python controls independently enumerate adaptive transcript paths with output-dependent numbers of real requests, both challenge branches, nonuniform weights, early abort, exact rational rescaling, the naive variable-survival negative case, and the smaller-cap subset incidence formula.

No new primitive, hardware test, standard-model proof, concrete hash guarantee, adaptive corruption with write/rollback powers, or coherent/pre-challenge decapsulation follows. No external use or real keys.
