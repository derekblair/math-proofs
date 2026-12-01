# Deficit-17 lone inward B16 at order 29, host 55

Scoped written result using the independently sealed order16/31 cap and smaller all-tree caps 2b−2. The order29 target is p with one rooted inward B16, eleven ordinary incoming singletons, and one outgoing singleton. It therefore has order29; we need 27 working incoming seats. This is the one branch that consumes all fifteen excess units at order29. The result concerns this high-inward lane only.

If a nonsink p has at least 31 predecessors, put B16 in its predecessor set, reserve its outgoing leaf and choose eleven unused predecessors. Otherwise discard the unique sink if present. In the working H, q=54 or55, every indegree is at most30. Its maximum m lies in {27,28,29,30} by internal averaging. A maximum vertex gives m≥27 predecessors S. Call a vertex low if its indegree is at most14. The number K of lows is at most floor((qm−q(q−1)/2)/(m−14)) by total degree deficit.

Ordinarily exclude all lows from S, trim k distinct original nonroot leaves, and put the reduced B in the remaining seats. Certified smaller caps are B15/28, B14/26, B13/24, B12/22, B11/20, B10/18. The table gives safe seats by the direct exclusion bound and a sufficient k:

|q|m|max low|safe seats|ordinary k|
|---:|---:|---:|---:|---:|
|54|27|2|25|3|
|54|28|5|23|4|
|54|29|9|20|5|
|54|30|11|19|6|
|55|27|0|27|2|
|55|28|3|25|3|
|55|29|7|22|4|
|55|30|10|20|5|

If B has at most three leaves it is universal in 27 by Dross–Havet; if at most four leaves it is universal in 28; if at most five it is universal in 30. These fit directly wherever m reaches the listed value. Checking each row against the availability of at least ℓ−1 nonroot leaves leaves precisely two possible shortages.

- q54,m29, B with five leaves and rooted at one of them. Trim four, requiring 22 safe seats, so at most seven low exclusions. If K≤7 exclude them all. If K=8 and any low is outside S, exclude all S lows. Otherwise choose a low v with at least four predecessors within the eight-low induced tournament by averaging and exclude the other seven. v is safe enough because its four predecessors are protected from the core. If K=9, total degree deficit 135 equals 9 times (29−14), so all lows have indegree14 and all other vertices have max indegree29. The low set receives 9·14−binom(9,2)=90 arcs from its 45 outsiders. Thus some maximum p sends to at least two lows, giving at most seven low S members; exclude them all.
- q54,m30, B with six leaves and rooted at one of them. Trim five, requiring 20 safe seats, and thus allowance of ten exclusions. If K≤10, or if at least one of the eleven possible lows is outside S, exclude only the S lows. If all eleven are in S, find v with at least five predecessors in the low induced tournament and exclude every low but v. Its five predecessor witnesses remain protected.

For every chosen core parent image, either it has degree at least15, giving at least 15−(16−k−1)=k initially unused incoming neighbors in H other than p (p cannot point to a member of S), or it is the sole protected low with its k predecessor witnesses. All parent images have at least q−1−m≥23 outgoing neighbors, so when the missing leaf is outgoing there are likewise ≥k candidates after excluding p and all others in the reduced tree. Assign the k leaves greedily; repeated parents cause no difficulty, because before each step at most k−1 new vertices have been used. At most sixteen S seats are occupied by B, leaving ≥11 inbound places. The outgoing degree of p in H is at least23 and at most k≤6 of its successors were used by repairs, since the reduced core was wholly in S. So an outgoing singleton always fits, no reliance on the discarded sink. The chosen root was never deleted, hence its required attachment arc into p is maintained.

Signed-orbit correction is separate: p has indegree12, outdegree1. Other vertices outside B are leaves; any other qualifying vertex inside B would have total degree at least13 and its branch-tree degree can be large enough, so we do not claim a separate exact strict orbit count without the existing finite normalization corrections. This note proves every raw canonical high-row marked shape, which is the needed coverage before global corrections.

Source cap provenance: sealed [order16/31 in #234](https://github.com/derekblair/math-proofs/pull/234), smaller capacities as cited there, and [Dross–Havet](https://arxiv.org/abs/1812.05167), ceiling(3(b+ℓ)/2−2). No order16/30 preprint premise, no exhaustive host census, no full tier claim.
