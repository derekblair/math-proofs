# Degree-five grouped cone certificate export

This is an exact certificate artifact for the degree-five bounded-incomparability case, not a proof of the unrestricted 1/3–2/3 conjecture. Source: grouped-enhanced-cone-replay.cjs at 378cee0c1be78647aad7bc23f2ba74bd69ca350d.

Files:
- grouped-enhanced-d5-export.cjs: deterministic original search with sparse certificate serialization.
- grouped-enhanced-d5-certificates.json: exported records.
- grouped-enhanced-d5-check.cjs: optimizer-free replay with exact BigInt arithmetic. It shares the column/tree construction with the exporter, so this is not independent review of those constructions.

Reproduce from this directory:
```sh
node grouped-enhanced-d5-export.cjs > /tmp/d5.json
cmp /tmp/d5.json grouped-enhanced-d5-certificates.json
node grouped-enhanced-d5-check.cjs grouped-enhanced-d5-certificates.json
```

SHA256 of the committed certificate: 0317cb3f369de94efe9428c1dc2f19858ad55124d54bcdb06eb7d44e96dcada6.

Each record is [prefix,kind,weights]. Prefix is the array of nonnegative forward-incomparability masks, with bit d-1 representing distance d (1..9). Kind O means ordinary suffix columns; G means grouped ideal/order columns. Weight pairs are [zero-based full row index, positive base-10 integer string]. Row order is:
1. internal incomparable pairs [i,j], j increasing, then i increasing;
2. cross incomparable pairs [i,t], interior i increasing, exterior t increasing (0..9), with m+t-i at most 9 and the corresponding mask bit set;
3. all exterior pairs [s,t], t increasing then s increasing, 0<=s<t<10.
For each column the row sign is 3*C-E, where C is the corresponding reversal count/lower count and E is its extension count. Grouped columns are sums over all legal orderings of the chosen exterior ideal, then divided by a positive common gcd. A nonzero, nonnegative integer weight vector must have nonnegative dot product with every column of the specified kind. Ordinary weight indices were mapped back before serializing, rather than using the filtered local row numbering.

The exact cover is 46,475 visited nodes, 23,362 invalid, 13,192 structural and 9,627 cone-pruned (5,798 O / 3,829 G), zero unresolved, maximum depth 5. Every cone-pruned node has a record. The verifier regenerates the deterministic valid/forced/structural prefix tree, requires the certified column roster to be nonempty, checks every certificate exactly, never calls the numerical certificate finder, and rejects unused or duplicate records. A separate implementation of the column and structural enumerators is still requested.

