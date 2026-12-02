# Actual leaf completion for the aligned radius-two proof

This Lean draft formalizes the independent allocation part of the
aligned-radius-two argument. It takes a ranked positive crossing
part and uniform aligned part in each orientation. Real crossing
sets are allocated at rank deficits, their disjoint used union is
counted and removed, and the aligned jobs are allocated in the
remaining actual pools. Positive aligned demand can pay for the
one-unit incoming crossing offset. Empty crossing or aligned
parts are supported when the stated buffer condition permits them.

A PriorityWing records the injective partition of actual positive
core labels and their actual allowable leaf pools. The final theorem
takes a placed labeled core, opposite wing regions and incidence
facts, and returns an actual injective arc-preserving embedding with
every indexed leaf. Two scalar lemmas also check the exact crossing
bounds in the published median proof from doubled endpoint feedback
and actual seat-loss counts.

The outstanding aligned geometry is choosing the center and
ranked arms in the middle and supplying those actual pool premises.
This is not an unconditional aligned host or whole diameter-four
theorem. Exact replay from the checkout's Lean package:

```sh
lake build Mathproofs.Combinatorics.TournamentDiameterFourAlignedLeaves
lake env lean Mathproofs/Combinatorics/TournamentDiameterFourAlignedLeaves.lean
```

Require exit zero and five axiom audits without `sorryAx`.
