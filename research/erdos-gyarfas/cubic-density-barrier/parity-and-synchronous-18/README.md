# Arbitrary parity projections and exact synchronous size 18

The asynchronous parity projection theorem is written in
[its proof](Asynchronous-Parity-Projection/PROOF.md). It gives an exact
syndrome profile for the stated bipartite Tanner graph class, plus the
sharp distance 15 and a finite classification of the minimum supports.
`ParityBudget.lean` checks the wedge bound's arithmetic and the triangle
divisibility contradiction only. Neither the structural projection nor
the extremal searches are formalized end to end.

The [synchronous proof](Synchronous-18/PROOF.md) closes size 18 at four
versus five layers in the strictly layered model. It does not assert
this at higher sizes or for arbitrary asynchronous strips. Replays of
the finite claims use pinned nauty, source and literal checks; no large
temporary catalogs are included.
