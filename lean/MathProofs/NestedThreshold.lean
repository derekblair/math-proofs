import MathProofs.NestedThreshold.Main

/-!
# Nested threshold site frontier

Umbrella module for the Lean proof of the headline of PR #137, the exact capsule and site
frontier for four nested threshold domains
(`research/dossiers/nested-threshold-site-frontier/`, preprint
`preprints/nested-threshold-site-frontier-December-10-2026/`).

* `NestedThreshold.Envelope`: the dossier's integer lemmas (`lower`, `boundary_mix`,
  `parity_floor`, `occupancy`), carried over unchanged.
* `NestedThreshold.Layout`: layouts as thresholds plus site counts per type, and
  admissibility in min form.
* `NestedThreshold.Lower`: every admissible layout meets the bound (`Layout.lower_bound`).
* `NestedThreshold.Constructions`: layouts attaining the bound (`attain`).
* `NestedThreshold.Main`: the generic frontier (`frontier`) and the title instance
  `C = 64`, `f = 6` (`frontier_64_6`, `frontier_64_6_at_130`, `unrestricted_64_6`).
-/
