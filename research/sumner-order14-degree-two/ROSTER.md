# Exact strict opposite-degree-two order-14 roster (packed implementation)

The maximum eligible opposite degree of an oriented tree is the maximum, over incident leaves, of the parent's number of neighbors in the direction opposite to that leaf edge. This roster counts exact maximum two, taking orientation-preserving isomorphism and global reversal as equivalences. It does not supply a tournament unavoidability result by itself.

## Completely enumerated marked representatives

By reversing arcs, choose a marked outward singleton leaf at p with exactly two inward neighbors. If the total outward forest size is s, choose two unordered rooted inward components of total size 13−s; choose an arbitrary rooted outward branch multiset of total size s−1, and add the singleton. The range is 1≤s≤11 and the largest required rooted component has order 11. This exhausts all eligible marked choices, retains loops over no other shapes, and then checks every vertex for a higher eligible degree before canonicalizing. The removal counter is raw, not a class count.

## Exact numeric encodings rather than probabilistic hashing

A rooted word opens with bit 1, has all signed child words, then closes with bit 0. Each child word opens with bit 1, then its edge-sign bit, then the contents of its own root (including closing 0). In a recursive parser the next 0 is closing, while the next 1 begins a child and is followed by one sign bit. This is unambiguous, and its signed subtree word has length exactly 3k for k vertices. An unsigned root word has length 3n−1 and starts with 1, so its positive integer representation has no loss of leading zeros or length. Sort signed child word keys by order then packed integer consistently, to encode precisely the multiset of oriented rooted branches. All integers in the code are <2^42, and exact in binary64. In particular a full order-14 key has 41 bits. Changing the sorting convention changes only representation, not represented classes.

The invariant undirected center set (one or both centers) is found by iterated synchronous leaf removal. Take the minimum unsigned key among those roots and both possible global signs. This is canonical modulo oriented isomorphism and reversal, since centers must map to centers and a literal code equality gives a rooted orientation isomorphism. Store keys in a Float64Array open-address table. The arithmetic mixer only determines an initial slot: probing compares exact full numeric keys, so no hash collision can affect resulting classes. A second ordinary JS Set agrees on the first 8,192 retained raw witnesses. Trees with more than two eligible opposite neighbors elsewhere are discarded.

## Reproducible exact result

The 4,526,055 raw choices have 1,031,511 rejected raw forms and yield 2,320,706 distinct strict-degree-two classes. A completely independent child-multiset generating-function coefficient recurrence checks the order-11 branch size count, 1,059,952, and every preceding order; the generated keys are strictly unique in each sorted branch list. Peak packed table capacity is 4,194,304 doubles (32 MiB for that array). The earlier checked degree-at-least-three family of 1,203,922 classes is disjoint; the combined roster size for maximum at least two is 3,524,628, not a 26-bound claim.

For s=10,11 there are no new classes: the two inward branches total at most three, so one is an inward singleton. The chosen outward singleton and s>1 force at least two outward branches. A third would give higher eligible opposite degree at the inward singleton; hence there are exactly two. Reverse all arcs and use that inward singleton as the marked outward one, getting total outward mass 13−s≤3. Both late choices were retained in the replay as an additional control.

Run `node --max-old-space-size=512 roster.js` (Node v24.22.3). Progress is stderr; JSON is stdout. No Lean, priority, or general order-14 claim.
