# Correct left-queue requirement for a directed median arm

For an oriented order-n tree in the deficit-18 zero-inward-excess sector, let p have D=n−18 incoming singleton children, a separate outgoing singleton, and an ordinary outward budget of sixteen vertices. An outward spine of i steps and any one of its remote incoming branches B are disjoint from that separate outgoing singleton, so b+i≤16 for b=|B|. The same inequality holds at the branch's attachment depth i if the chosen spine continues beyond it.

Reserve a left lane of width 2(D+M)−1, where M is the total order of all remote incoming components. At an anchor depth i, median feedback and subtraction of at most i already occupied intervening core vertices leave at least D+M−ceil(i/2) compatible available sites before any left job is placed. With left prefix mass P ending at this branch and cap u for its arbitrary rootless copy, the sufficient inequality is

    P + u−b + ceil(i/2) ≤ D+M.

Treat each hidden incoming component individually. When u−b+ceil(i/2)≤D for every remote component, place these first (each prefix P≤M), then the D unmarked-slot singleton jobs at p. Thus the direct right-queue test is sound in this sector *if this left condition is checked* or if it follows independently from a parameter bound. In particular the already verified small branch caps u≤2b−2 for b≥3 except u≤21 at b=11, and u≤b for b≤2, give u−b+ceil(i/2)≤14 for b+i≤16. The bound does not assume that the original left-side filter was exhaustive at smaller D.

Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 checks the signed branch-margin and integral deadline/prefix arithmetic, with only propext and Quot.sound. The actual tournament feedback/arm placement and branch-cap premises are mathematical reductions, not end-to-end Lean declarations. The re-audit of which original order bounds have all other premises intact is separate; in particular this note does not restore the withdrawn blanket lower-order conclusion.
