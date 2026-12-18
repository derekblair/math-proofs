# Two exact radical-half pruning rules

This is a search improvement for the [fixed radical-half replays](RANK-EIGHT-D160-HIGH-NINE-RADICAL-REPLAYS.md), not a new distance bound or Lean proof.

Let r be the fixed nonzero radical, b the required local Walsh support bit on the two halves, and y₀ the chosen peak. Write the phase as q(y) = Q(y) + bit₁(n(y)) over F₂, where Q is the baseline quadratic obtained from the parity of n, and n(y) counts negative signed correction terms at y. The half condition requires q(y+r)+q(y)=b. At the peak, n(y₀) is the fixed negative quota. At y₀+r the count becomes that quota plus the number of positive terms in the odd half minus the number of negative terms there. The condition therefore gives exact allowed counts modulo four for the number of negative terms in the odd half. The sum of positive and negative counts there also has prescribed parity by the support XOR.

Next fix all selected negative corrections in the smaller-search half, including any prefix decisions. Each remaining negative correction is in the other half. Its contribution to the count at y+r is then either the same as at y for every remaining correction, or the complement for every remaining correction. For each pair of frequencies, enumerate the possible count of selected negative terms at y. The other count is determined by the quota and the fixed terms. Retain it only if both signs exist in the palette and their exclusive-or is b. This replaces the two separate scalar cuts with one stronger exact cut. The later rank, signed pins and opposite checks remain unchanged.

The table compares search nodes in the old fixed-half driver and the paired driver. Their final rank-six, pin and opposite-test counts agree in every row. Scalar counts can differ because the new cut rejects some assignments earlier. Node changes describe these instances, not an asymptotic or wall-clock claim.

| Total flips | Local count | Extra | Radical / opposite half | Old nodes | Paired nodes | Opposite tests |
|---:|---:|:---|:---|---:|---:|---:|
|11|11|3 positive|60 / 1|2,734,615|1,303,924|192|
|11|11|15 positive|15 / 1|1,306,082|923,280|2,460|
|11|11|15 positive|31 / 1|4|0|0|
|11|11|3 positive|61 / 0|1|0|0|
|13|12|15 negative|112 / 0|9|0|0|

All opposite tests in these controls reject. To reproduce, compile either `exploratory/rank-eight-d160-full-nine-ten-fixed-half.cpp` or `exploratory/rank-eight-d160-full-nine-ten-fixed-half-paired.cpp` with `g++ -O3 -std=c++20`. Set `R7_RAD` and `R7_H` from the table and pass `total count extra -1 sign 0 0` to the resulting executable, with sign ±1 as specified.
