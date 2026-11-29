# Rooted two-terminal load projection and clipped cuts

On any marked rooted trivalent tree, choose a subset of marks. Identify all leaves in this subset to one terminal and all other leaves to the other. The normalized load at the selected terminal is the parity sum of the original loads over that subset; its two complementary clipped cut costs are unchanged. Thus this is a scalar statement for every subset, not only singletons.

The normalized stem is A; the four scalar load indices are 0, A, B, and A+B in that order. The paired cut convention in this file puts the selected terminal on side zero in the first orientation. With that convention the exact closed list of twelve cost/profile states is:
- Only 0 at (1,0), or only A at (0,1), for monochromatic trees.
- Both nonstem colors at (1,1).
- Both nonstem colors and 0 at (1,2).
- Both nonstem colors and A at (2,1).
- All four colors at exactly the remaining seven clipped adjacent pairs with both components at least 2.

The table lemma checks every binary fork transition in ordinary Lean, then inducts over trees of arbitrary depth; a literal tree for each table row proves that every row is attained. The final theorem uses the sum of the two cut orientations: if one arm is absent for this mark subset and two present arms both have narrow scalar profiles, the absent arm contributes 1 and each narrow arm at most 3, so the sum is at most 7. A 4-robust center requires at least 8 over the two orientations, so at least one present arm is scalar-full. If two arms are absent, the same argument forces the unique present arm scalar-full. Initial support assumptions additionally determine which branches are mono; robustness by itself does not require a mark to appear in two arms at an arbitrary junction.

For an exact search using a permissive tau-closed color mask for a candidate arm, compute its four scalar slice intersections. An actual profile must be a subset, so a nontrivial terminal split missing either nonstem color is impossible. Otherwise a missing stable color immediately gives a strict oriented upper cut bound by the list. If one uses the original five-mark catalogue's complement-first mask convention, exchange the two cut components. An independent C++ validation of that convention over 8,958,450 literal full-support thin profile/subset pairs found 1,372,980 narrow pairs and zero discrepancies.

Run `lean SingletonCutFlux.lean` on Lean 4.27.0. No native computation or compiler axiom is used. The theorem does not solve the general six-mark problem.
