# Distributed rank-neutral rare corrections and a remaining-class search oracle

This packet proves new sufficient shapes and an exact conditional oracle for the three last normalized ten-signature classes, not their full closure. Under literal normalization the nine/ten ordinary pair controls give K5-minus-one or K5. The preceding unconditional ordinary full-rank theorem lets them correct any balanced ordinary offset once the rare mark has the desired value. We first fix the colours that guarantee ordinary rank, then make independent physical choices affecting rare load without losing that rank.

## A universal linear-time rare-mask gate

On the ten-tag cubic junction tree, every shaft's rare/nonrare word has the exact endpoint-conditioned F₂² rare-load mask from the previous binary state proof. Here use the four-bit vector mask, not its scalar projection, even for a degree-one selected rare tag. At any fixed core endpoint colouring, every shaft's set can be varied independently; the complete rare alternatives are their XOR sumset, also including the two nonstem choices from the rare tag if present. Ordinary tag subtrees have zero rare load. This identity is exact for the normalized literal model and sufficient for any nested selected pair-only tag because its literal transfers can be simulated.

A rooted tree DP stores, for each incoming hue, the possible four-bit sums as the actual endpoint hues vary. A shaft tries the other endpoint hue and XOR-sums the exact shaft mask with that branch's mask; a fork combines the two other port hues, in either order. Because the tree has no shared downstream color variables, independent choices can be combined. There are only 15 nonempty masks and three hues, so each edge/fork costs a constant after its binary word transfer has been evaluated. If every possible final mask contains the desired rare load, then any ordinary full-rank assignment works. Full masks everywhere at the root suffice for all loads. This tests genuine physical attainable sets; it does not declare noflow when some unfavourable mask exists.

Strict distributed positives:
* Two isolated-rare shafts each having at least four runs suffice. If a shaft is complete, use the single-shaft result. Otherwise after clipping constant runs, the only nonfull profiles of four/five runs are alternating singleton words 0101,1010,01010,10101. At every feasible endpoint pair each of their masks has size at least three. Two such masks have full XOR sumset: if |A|+|B|>4, for every x the sets A and x+B intersect.
* Two shafts with the 0110 transfer at a shared cubic junction suffice. Off-diagonal cells are already full. If both actual endpoint pairs are diagonal, their sets are {0,h} and {0,k} at the hues of the respective shared ports. Those hues differ by properness, so they span all four values.
* More generally any independently conditioned pair of masks of sizes ≥3 and ≥2 suffices.

A robust isolated-rare literal negative control for the universal **gate** places four rare singleton leaves on four different selected ordinary pendant shafts. Their separate paths to the four ordinary tags prove the rare cut bound, and ordinary K5 gives every other cut. All fixed endpoint masks of this model are singletons, so the universal gate fails, yet its successful rank-guided outcomes are tested separately. This demonstrates why the gate is not a characterization of rare-palette feasibility or an actual counterexample.

## A rare-tag pendant can be freed from ordinal rank

For degree one, rather than fix the distinguished tag's own hue, take only the ordinary nine-control hull. Its one extra offshoot contains the selected rare pair cherry and the binary pendant word above that cherry. At a fixed outer stem A and other hues B,C, this whole rooted offshoot has exact rare profile:
* empty pendant word: {B,C};
* nonempty entirely ordinary word: {A,B,C};
* nonempty entirely rare word: {0,B,C};
* any word containing both bits: all F₂².

To append a fork, the child stem h is either of the two nonstem hues, and the new pendant leaf hue is A XOR h. Take the union of the child profiles shifted by that leaf hue exactly when the bit is rare. The four profiles form a closed eight-transition table (ordinary Lean); the full state is absorbing, so this is an all-depth result, not a bounded enumeration. A mixed pendant word therefore supplies any needed rare demand at fixed junction stem, independently of ordinary rank hues. It can solve even if no shaft by itself has a complete endpoint-conditioned mask.

A separate unconditional statement does not require literal normalization or robustness: for either degree-one signature, **every balanced load target with nonzero rare coordinate is attainable**. First take any proper ordinary K5-minus-one rank-eight assignment, and hold all exterior and ordinary subtree choices fixed. At its nonzero stem the actual rare pair-only twig simulates two distinct literal rare values. After adding the fixed exterior rare load, at least one resulting rare total is nonzero. Map it to the requested nonzero by a single global palette permutation, which preserves ordinary rank, then use ordinary switches to restore the five exact other requested coordinates. This says nothing about the remaining rare-target-zero demand.

## Exact given-instance rank-guided oracle

The universal gate ignores correlations with the rank event. For an exact check of this sufficient **method**, enumerate the at most 3^(m−1) possible stem words of the m=9 or 10 ordinary tags after setting one observed hue to 1 by a global palette. Keep precisely the full-rank words. For a retained word, run an ordinary tree DP conditioned only on the ordinary tag stem colours, now taking unions over all compatible interior endpoint palettes as well as independent XOR sums. The rare tag is not pinned. Add the resulting F₂² masks and saturate nonzero entries by the global palette symmetry. For each rare demand found this way, the corresponding full-rank assignment can independently correct all ordinary demands. Runtime is O(3^(m−1)·N) for the two fixed signature graphs and core of physical size N, carrying constant-size masks after words are evaluated. This may be used on the earlier exact compressed normalized rank-guided models. A negative result only excludes this strategy, not affine solutions at lower rank.

The two DP recurrences differ intentionally: the universal gate keeps a **set of masks** for endpoint colourings, while the conditioned oracle unions these masks once all ordinary rank-observed hues are fixed. Conflating the two would lose the universal guarantee.

## Replay and scope

Run sh replay.sh with Python and ordinary Lean. It checks 440 independent literal expanded-tree palette comparisons, 511 literal rare-pendant words, four complete independent rank-guided comparisons, strict positive and negative gate controls, the exact four-state pendant transition, and finite sumset and local-shaft identities. No actual full missing case is solved here. The ordinary rank and binary shaft interpretations are from our preceding replayed checkpoints and are not redundantly run inside this packet.
