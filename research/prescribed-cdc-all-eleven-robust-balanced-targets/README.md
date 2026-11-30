# Balanced targets in the robust eleven-signature star theorem

This is a target-aware extension of the preceding zero-load robust eleven-signature theorem. The eight nonstar missing-four types already allow arbitrary balanced target loads without robustness. The present addendum proves that the **missing four-star** also allows every balanced load tuple **under the same rare marked cut threshold four**. It does not remove robustness from that signature case, or prove the whole robust six conjecture.

We reuse the identical exact rank-failure probability calculations (two ordinary sister groups at most 1/4; final path with one ordinary sister and one set-aside rare sister at most 5/8), and the same certified cut/Fourier hull for the zero target. No new finite graph-census assertion is made.

## Target-aware normalization and lifts

Fix a balanced target on all six marks, and write v for the desired rare load. If a suitable colouring is found with rare load v and full span on the five nonrare marks, its discrepancy from the target on those five has sum zero, by conservation at the physical cubic vertices and balance of the target. Independent literal relative loads of the K5 (or K5-minus-one) controls correct that discrepancy while retaining the rare load. This is the same rank correction whether v is zero or not.

Every earlier normalization branch needed in the star case can be applied to a hypothetical failure to realize this fixed target:

1. Monochromatic contraction preserves the full relative profile (its sole mark load equals its stem), not just zero-load feasibility. Preserve the selected pair supports and extend the eleven controls to maximal same-support twigs; distinct maximal pair supports remain disjoint on six marks. If the chosen rare control has at least two surviving physical leaves of BOTH marks, its fixed-stem scalar rare profile is already full by the six-state two-mark recurrence. In that case independently use the other ten K5 controls' rank and fix rare to v. Thus no use of the zero-only global same-pair theorem, or even a group-flow theorem after identifying two marks, is needed for this reduction. The remaining rare control has a rare or ordinary minority as before and its exact short profile obtained by comb shortening.
2. In any rooted exterior offshoot disjoint from all eleven controls that contains rare together with nonrare, binary local normalization gives at least two attainable scalar rare loads. With at least three, those and two distinct rare-pair options sum onto F2²; with exactly two, the option direction is the exterior twig stem and the K5 with two unequal anchors lemma makes those directions different. Both repairs attain an arbitrary prescribed rare correction, not just zero.
3. The pendant exclusion at a K5 tag absorbs that one control into a mixed rare twig and applies the same two alternatives with K5-minus-one and two unequal anchors (or unanchored sufficient width). At the rare tag, maximality forces a separate ordinary nonrare branch at the first attachment, and an ordinary rare attachment later would give two counts on each side after binary normalization and a full scalar profile. Again the resulting rare correction ranges over every value. No arbitrary-target assumption is needed on the discarded K5 control.
4. An interior broad shaft, or a rare-majority comb on a positive nonrare pendant, gives every rare correction while retaining rank by the previously proved sumset or two-possible-stem arguments. In all other cases use the exact joint shaft reduction and exact rare-limb canonical types. The ten ordinary pendant deletions lift by rank-preserving alternate hues at the edited stems. Those edits never change rare loads. The remaining robust cut is preserved exactly up to threshold four, as before.

Thus we may use precisely the reduced model of the zero-target theorem. There is no reliance here on a zero-only consequence in steps 1–4.

## Nonzero rare target at the final seam

Under the uniform law conditioned on a chosen stem hue A, call the other hues B,C. Let the exterior rare XOR have probabilities p0,pA,pB,pC with pB=pC (palette symmetry fixing A). For different choices of the actual named colour A, these relative probability categories are permuted covariantly. The rank-failure event is palette invariant, so the existing bounds hold after conditioning on whichever A is chosen. We do not assert palette invariance of the good-rare event for a fixed nonzero v. Instead choose the palette's observed stem beforehand to optimize that event.

If v=0 apply the earlier theorem and Fourier bound. Suppose v≠0.

* **At least two ordinary sister groups, literal limb:** take A=v. Translating by v permutes B and C and preserves their two-element set. The rare-good event is unchanged from the zero-target calculation and has probability at least 25/64 > 1/4.
* **At least two ordinary groups, rare-minority limb:** the forbidden exterior XOR is exactly v. Among the relative masses pA,pB,pC at least one is at most 1/3. Choose the observed stem hue so that the fixed target v lies in that category (A, or one of the other two). Then rare-good probability is at least 2/3 > 1/4.
* **At least two ordinary groups, rare-majority limb:** the forbidden exterior XOR is v+A. Choose A different from v. The forbidden value is then a nonstem nonzero hue, of mass pB=pC≤1/2. Rare-good probability at least 1/2 suffices.
* **Exactly two total groups with one rare sister:** as in the zero-target proof, set aside the rare sister and its single K5 tag. If the rare limb is majority, the local group is full-scalar and K5-minus-one rank suffices deterministically. Otherwise the set-aside group's allowed rare loads are all nonzero at any stem. The forbidden exterior XOR is exactly v; select the observed stem hue to make its mass at most 1/3. Rare-good probability is at least 2/3, strictly above the exact caterpillar rank-failure bound 5/8.

Therefore each case has a favourable simultaneous sample. Adapt the ordinary sister groups without touching rare, assign the rare limb or set-aside group to attain v, and use independent toggle rank to realize the entire balanced target. This proves the advertised extension. Retain the earlier zero-target scope when invoking operation-specific lemmas not audited here (for example the separate global same-pair repair).

## Lean check

Ordinary Lean checks the finite F2² translation and nonstem identities and the exact mass normalization inequalities. The graph/conditional probability argument is written above. The separate previous rank/Fourier replays are not silently promoted to a full graph theorem in Lean.
