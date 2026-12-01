# Additional all-jump diagonal families of generalized Petersen graphs

For every integer k ≥ 3, GP(5k,k) is Hamilton-connected. Also, GP(6k,k) is Hamilton-connected for even k, and Hamilton-laceable for odd k. These are two slices of Pensaert’s conjecture, not a proof for arbitrary n>3k. The proof uses explicit finite certificates; the unbounded graph assembly is written, not entirely formalized in Lean. No priority claim.

## A common splice proof

In GP(mk,k) the quotient by the column index modulo k has m outer rails and 2m vertices per column. The inside of a column consists of its m-cycle on the inner rows and the m spokes. From column i to i+1 each outer rail keeps its row; at the wrap from k−1 to 0 it advances its row by one modulo m.

Adding two columns at a cut requires a separate gadget for that cut's selected rail mask. Each certified gadget partitions all 4m new vertices into paths, one for each active rail r, from row r of the first column to row r of the second. Replace the corresponding former crossing edge by the gadget path and the two attachment edges, reversing the traversal when necessary. At the old wrap cut the right attachment retains the row rotation. The interiors partition the new vertices, so the old spanning path becomes a larger spanning path. The right boundary has the same mask, allowing arbitrary repetitions; at any other cut the mask stays unchanged after reindexing.

For m=5 the table verifies 15 masks, for m=6 it verifies 41. It is not necessary that every nonempty proper mask admit a two-column gadget. The certificate separately verifies that every required insertion site in every base path uses a certified mask.

## Finite capture

Rotate simultaneous outer/inner indices so that the first endpoint is at column 0 and row 0 or m. If the second endpoint is at column 0, reduce the one gap k−1; otherwise reduce separately the gaps on either side of its column. Keep a gap of size 0 or 1 unchanged, and replace every larger gap x by 2+((x−2) mod 2). This preserves parity, and a k≥3 input never shrinks below 3. At most eight columns remain. The base table covers all allowed endpoint cases and marks a usable cut in every gap reduced through the second rule. Pump out the discarded even lengths; the endpoints move as required. For m=6 and odd k, the graph is bipartite by outer index parity and opposite parity on the inner vertices. Its even vertex count forces opposite colors at the endpoints. In m=5 the condition does not arise, because n and k have the same parity.

## Checks

- GP(5k,k): 336 reduced spanning paths; 15 exact local gadgets; 2,124 independent literal pump replays.
- GP(6k,k): 298 reduced spanning paths; 41 exact local gadgets; 1,912 independent literal pump replays.

Use Lean 4.34.1 on each standalone Lean file. They check concrete GP adjacency, endpoint labels, exact vertex census, usable cuts, mask membership and gadget paths with kernel reduction. Run `node audit.js multiplier5.json 5` and `node audit.js multiplier6.json 6`; `node generate.js 5` and `node generate.js 6` regenerate the two tables. The generator uses a frontier matching transfer; the audit instead reconstructs and walks literal graphs, and does not import that transfer.

[Pensaert’s thesis](https://uwspace.uwaterloo.ca/items/9349e19e-79a4-4dd1-8249-3ccc53beb909) states the broader conjecture and proves the distinct n=3k+1 case. See #238 for the n=3k boundary and #239 for n=4k. Those paths and this report do not establish the unbounded family for any other multiplier. No end-to-end unbounded Lean result or publication priority claimed.
