# Six parity equations preserve either internal edge of a rainbow triple

Let H be a Hamilton cycle in a finite simple quartic graph. Suppose its complementary 2-factor has exactly three cycles and a consecutive red path z₁,z₂,z₃ meets all three. There is a different Hamilton cycle containing z₁z₂. By reflection there is also a different Hamilton cycle containing z₂z₃; the two assertions need not choose the same cycle. In particular this proves the ordinary second-cycle assertion for the separated alternating three-cycle family. The full Sheehan conjecture remains open.

Use the [eight-port construction](EIGHT-PORT-THREE-CYCLE-THEOREM.md): deleting z₁,z₂,z₃ leaves a graph K with eight labelled ports in groups 012 | 34 | 567. Its planted edge partition has path pairing 05 on the red side and 12|34|67 on the blue side. A possible local state partitions all edges of K; each side spans K as a path cover, with its port pairing, or as an entire Hamilton cycle if no ports are used. Repeated port vertices are allowed as in the companion: two assigned labels at a single vertex may describe a singleton path. The capping and connectivity tests below are exactly the companion's bijection, including the zero contribution of a cap loop.

A state can produce a Hamilton cycle retaining z₁z₂ if one of its side pairings can be joined into one cycle using a spanning path cover of the deleted vertices that contains z₁z₂. The possible complementary pairings are: any one pair joining 012 to 567 (retain both internal edges), or u-v plus any pair in 567, where u∈012 and v∈34 (retain only z₁z₂). No other shapes can retain the edge. This condition depends only on the labelled state, even when some physical endpoints coincide.

## The three equations and their reflection

For each displayed perfect matching on the eight ports, add its four labelled caps to K. Use the Thomason even-count equation for unordered Hamilton decompositions placing the two marked caps on the same side. Here a notation such as 03 means the cap between labels 0 and 3.

| Added caps | Same-side pair |
| --- | --- |
| 03, 15, 27, 46 | 03 and 27 |
| 05, 17, 23, 46 | 17 and 23 |
| 07, 13, 25, 46 | 07 and 13 |

Use these three equations and also their images under σ=(5 6). Each row is zero modulo two by [Thomason, Theorem 2.1](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf), or trivially if a cap is a loop. Reflection σ here permutes abstract labels in the row definition, not physical vertices or the graph. It preserves the allowed outside pairings because both permuted labels belong to the same deleted vertex's group.

We check that the sum of the six row coefficients vanishes on every state that does not splice while preserving z₁z₂. The following is a direct argument on abstract pairings, without needing to enumerate them.

First, the three base rows all contain 46, and their remaining three caps are the three cyclic perfect matchings from U={0,1,2} to V={3,5,7}. For any perfect matching on U∪V, an even number of those three cap matchings makes their union connected. If the given matching is entirely cross, a relative permutation must be a 3-cycle, giving either zero or two. Otherwise there is exactly one cross edge, shared with exactly one of the three cyclic matchings. That union is disconnected whereas the other two are connected: two perfect matchings on six points can be disconnected only if they share an edge.

* **No ports on one side (0+4 caps).** The all-cap side automatically meets each same-side condition. If its matching contains 46, it disconnects for every base row. Otherwise delete 4 and 6 and join their two partners in the local matching, which contracts the segment through cap 46. Joint connectivity is precisely the six-point test above, giving even base contribution. The same holds for the reflected rows.
* **One port pair on one side (1+3 caps).** If the singleton cap joins 012 to 567, the state already has an allowed splice. For other singleton caps in a base row, the only possibilities are 46 or a cap incident to 3. The latter is always marked and cannot be a singleton while satisfying the same-side condition. For singleton 46, the remaining side again meets the six-point test, giving even contribution. The sum on a state without an allowed splice is also zero for the reflected rows.
* **Two port pairs on both sides (2+2 caps).** The marked pair occupies one side and the other side uses 46 together with u5 for some u∈012. Connectivity requires its local pairing to be one of u4|56 or u6|45 (not the cap pairing itself). The second alternative already splices with the outside cover u4|56 retaining z₁z₂. In the first, the state is fixed by σ: its local pair 56 is preserved and the other side has neither 5 nor 6. Thus any coefficient on a nonspliceable state from the base rows cancels against its reflected coefficient.

Finally the planted state is counted once: only the second base row has singleton 05 and, on the other side, the union of caps 17|23|46 with 12|34|67 is the cycle 1–2–3–4–6–7–1. The marked caps lie together there. None of the reflected rows has cap 05. Thus the six equations contribute one on the planted state and zero on every state not already giving a Hamilton cycle that retains z₁z₂. If H is the only Hamilton cycle retaining that edge, the only contributing state is its own edge partition, which occurs once. The six even equations then sum to one, a contradiction.

## Independent checks

The direct JavaScript verifier checks the six rows over all 840 abstract states. The Lean checker enumerates the 27 outside pairings and the abstract states under alleged edge-preserving uniqueness. It verifies that the six rows XOR to one on the planted state and zero on all 597 other allowed states. The local certificate is kernel-checked with `propext` only; the graph reduction and the proof above are mathematical, not a full Lean formalization. Separate exact elimination recovers a 65-row pair-only certificate, independent of the six-row table. No arbitrary prescribed-edge claim, novelty claim, or general solution.
