# A deterministic soft-O(X^(2/5)) sieve for mixed squarefull/cubefull neighbors

**Result.** On a word RAM with O(log X)-bit values and polylogarithmic-cost exact arithmetic, there is a deterministic algorithm to list every adjacent pair with both endpoints in [1,X] and with a squarefull integer on one side and a cubefull integer on the other, in O(X^(2/5) polylog X) time and O(X^(1/3) polylog X) space. In particular it handles the requested orientation in [Erdős #366](https://www.erdosproblems.com/366). This is an algorithm for finite searches, not a proof that the unbounded problem has no solution.

## Arithmetic reduction

Every cubefull endpoint C has a unique representation C = a³b⁴d⁵ with b and d squarefree and coprime, by the prime-exponent residues modulo 3. Both choices C−1 and C+1 are tested, within the stated endpoint bound. Set B = ceil(X^(1/5)). For each neighbor N, if some prime p at most B has valuation exactly one, reject N. Otherwise strip the powers of all those primes. The remaining cofactor r is squarefull if and only if r is 1 or a perfect power of exponent at least 2.

For the only-if direction, all prime factors of r exceed B. If r were squarefull but not a perfect power, the gcd of its positive prime exponents would be 1. There must be at least two exponents, each at least two, and their sum is at least five: the only possible sum four is the pair 2,2, whose gcd is two. Thus r > B^5 ≥ X, impossible. The converse is immediate. This cofactor criterion is used by the earlier [cubefull-side search](https://github.com/techno-optimist/erdos-frontier-atlas/tree/main/certificates/erdos-366).

## Batched sieve

Partition each variable into dyadic intervals [A,2A), [D,2D), [E,2E), considering only boxes whose lower corner satisfies the product bound. In a box, vary the coordinate with the largest dyadic start. Holding the other two coordinates fixed gives a row C = c t^e, where e is one of 3, 4, 5. Clip each row exactly at X, and mark out slots that violate the squarefree or coprimality conditions. Unused slots are harmless.

For each prime p≤B create three lookup tables, one per exponent e giving, for every residue q, all nonzero t residues modulo p satisfying q t^e = 1. Construct them by enumerating the nonzero residues t and appending t to the table at q=t^(−e). Each cell has at most e entries. Process primes outermost; one prime's tables can be discarded before the next. Within a row the relevant q is c modulo p for C−1 and −c modulo p for C+1. Thus we visit only the at most e arithmetic progressions of t values where that prime divides that neighbor. In each visited slot we reject immediately if p² does not divide the current cofactor, otherwise strip every factor p. Earlier prime divisions do not affect divisibility by p. Unvisited slots are coprime to that prime. After the sieve use exact integer-root tests for the perfect-power criterion above.

## Bound

Write the dyadic starts in sorted order U ≤ V ≤ M. Independently of which exponent belongs to which coordinate, the box lower corner product is at least M³V⁴U⁵, by assigning the least exponent to the largest start. Since M≥V≥U, this is at least V⁷U⁵ ≥ (UV)^6. Therefore each box has at most UV ≤ X^(1/6) rows. Its slot count is at most UVM ≤ X^(1/3) by the same product bound. There are only O(log³ X) boxes.

For one prime and one row of slot length L, the visits plus lookup cost are O(1+L/p). Summing over primes and rows costs at most O((BX^(1/6)+X^(1/3)log B) polylog X). The inverse-residue tables cost O(sum_{p≤B} p) modular operations when inverses are precomputed by the usual recurrence modulo a prime, hence O(B²) arithmetic operations. Exact root checks on the remaining O(X^(1/3) polylog X) slots take polylogarithmic time per slot. Since 1/5+1/6=11/30<2/5, the deterministic bound is controlled by the O(B²) lookup construction. Prime tables are only O(B) space at a time, so slots control the space bound.

For comparison, generating the complete squarefull list takes order X^(1/2) slots before checking pairs. The published cubefull-side sweep tests neighbors individually via trial division, yielding a straightforward soft-O(X^(8/15)) upper bound for that strategy. The theorem here is a sharper worst-case guarantee, not a CPU speed claim about those implementations or a claim of bibliographic priority.

## Reproduction and scope

```sh
c++ -O3 -std=c++17 mixed.cc -o mixed
python3 controls.py
./mixed 1000000000000000
```

Output orientation 0 denotes squarefull followed by cubefull; orientation 1 denotes cubefull followed by squarefull. The independent exact factor-sieve checks several small windows and recovers the positive reverse controls (8,9) and (12167,12168). The implementation is a reference prototype with bounded 128-bit arithmetic and in-memory slots, not a claim to have exceeded the earlier main-question search cutoff. No Lean verification is asserted.
