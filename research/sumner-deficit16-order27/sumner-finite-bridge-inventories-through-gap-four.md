# Exact Sumner boundary inventories through four orders below stability

The normalized p has d=n−k incoming branches and one reserved outgoing singleton. The excess is k−2. The exact multiset coefficient, slot truncation and signed unrooted normalization are as in the pinned gap-three inventory proof. At gap four, a single ambiguous center has degree at least 2d and therefore incurs at most four non-singleton excess units. The rooted shapes up to order five suffice. For two distinct qualifying centers, their degrees are at least d+1, so there are at most three further units of degree excess. Their internal skeleton has at most five vertices. The verifier enumerates all such skeletons by Prüfer words, chooses the arc signs and each count of inward singleton edges, then joins exact signed marked words to the minimum code over all root positions and both global signs. Three qualifying vertices are impossible at these parameters by their total degree excess.

The rooted shape catalogue for the single-center case is independently derived from all labeled trees on each of orders 2–5, retaining one code at the specified root. It gives 1,2,4,9 shapes respectively. The executable repeats the known controls through gaps zero to three and obtains these new exact targets:

| Deficit | Order | Strictly new classes | All qualifying classes |
|---:|---:|---:|---:|
| 15 | 25 | 850784506 | 1051050976 |
| 16 | 27 | 4485529726 | 5536582331 |
| 17 | 29 | 23724663955 | 29261247988 |
| 17 | 30 | 23724665464 | 29261249530 |
| 17 | 31 | 23724665694 | 29261249763 |
| 17 | 32 | 23724665728 | 29261249797 |
| 17 | 33 | 23724665731 | 29261249800 |

The gap-four corrections (slot failures, higher-sector overlaps, and duplicate words) are (790,244,596), (863,244,596) and (936,244,596) for deficits 15,16,17. No embedding claim follows from the inventories. The readback executable is `sumner-finite-bridge-inventories-through-gap-four.js`. [Pinned gap-three baseline](https://github.com/derekblair/math-proofs/pull/234)