# Tokushige dimension 34: Lean bound for ranks 5–22 over supplied laws

The theorem `Tokushige34.Hull17.supplied_one_hue_bound` bounds the weight outside the rank-dependent interval `[12-r, 11+r]` in any one hue, for ranks 5 through 22. It takes two ordinary rows from the supplied size-12 bank and one exceptional row from the supplied size-10 bank. The bound is the corresponding entry of the explicit benchmark vector.

The script checks assignment of each supplied ordinary projection to one of 17 stochastic hulls, verifies the exceptional hull and exceptional fallback, and covers the 153 unordered pairs of ordinary hulls. The final theorem uses commutativity of the ordinary pair convolution to include both orders. The theorem applies to the packed probability weights in the statement, without floating point.

Replay with Lean 4.34.1: `sh REPLAY.sh`. The standalone source is split into six pieces only for transport. The successful check printed only `propext`, `Classical.choice`, and `Quot.sound` as dependencies.

**Scope:** This is a theorem for the supplied banks and one hue, not a standalone formalization of the dimension-34 result. It does not prove that the supplied banks exhaust the physically generated laws, the joint-hue/grid implication for the nine exceptional profiles, or completeness of the earlier atlas.
