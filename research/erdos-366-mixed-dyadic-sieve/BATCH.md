# Cube-root time by batching exact neighbor tests

**Theorem.** There is a deterministic algorithm listing all adjacent pairs with both endpoints in [1,X], one squarefull and the other cubefull, in soft-O(X^(1/3)) bit operations and soft-O(X^(1/5)) working bits, excluding streamed output. For two cubefull endpoints the same time bound holds with soft-O(X^(1/7)) working bits. These are finite exact searches for [Erdős #366](https://www.erdosproblems.com/366) and its two-cubefull variant, not an unbounded resolution.

This improves the earlier residue sieve in [PROOF.md](PROOF.md). The primitive for batching small-prime tests is the standard product/remainder-tree method from [Bernstein's batch-factorization notes](https://swc-math.github.io/aws/2006/06BernsteinNotes.pdf); the bit bounds use fast integer multiplication and division. The point here is to batch the two distinct exact predicates that arise together in the cubefull-endpoint enumeration, so neither individual factorizations nor a stored squarefree table is needed.

## Exact predicates

Let k be the required neighbor fullness, 2 or 3. Put B=floor(X^(1/(2k+1)))+1 and let P be the product of primes at most B. Stream candidate cubefull endpoints a³b⁴d⁵ with gcd(b,d)=1, without yet requiring squarefreeness of b,d. In each batch of at most B valid-bound neighbor records, ask one remainder tree for P modulo each b,d and candidate neighbor N. This works for repeated moduli. With g(u)=gcd(u,P mod u):

- To check that u=b or d is squarefree, test gcd(u/g(u),g(u))=1. If a repeated prime exists, it is at most sqrt(u)≤X^(1/8)≤B, and the gcd detects it. Accepted a³b⁴d⁵ representations are unique by exponent residues modulo 3.
- For each neighbor N, require g(N)^k to divide N. Strip out the parts supported on g(N) by repeatedly dividing by gcd(current,g(N)) until that gcd is 1. All stripped-prime valuations were checked to be at least k.
- The remaining cofactor r has only prime factors greater than B. Since B^(2k+1)>X≥r, it is k-full precisely when it is 1 or a perfect power of exponent at least k. Indeed, one prime factor is immediate. If there are at least two distinct primes and every valuation is at least k, the two exponents must both equal k and there can be no third prime: any larger total exponent would be at least 2k+1. Exact integer-root tests check perfect powers.

## Bit complexity

There are O(X^(1/3)) generated triples even before the b,d squarefree check: sum the bound X^(1/3)b^(−4/3)d^(−5/3) over b,d. Both series converge. The nested range loops incur at most this many iterations up to constant multiples: every feasible b,d contributes its a=1 slot, and every feasible b contributes d=a=1. The shared primorial and its sieve take soft-O(B) bit work and storage. A balanced product tree of O(B) moduli of O(log X) bits has O(B log X) total bit length per level; top-down remainder reduction obeys the same bound, irrespective of whether the moduli are coprime. Fast integer arithmetic and polylogarithmic overhead for the gcd and root tests give soft-O(B) time and working bits per batch. There are O(1+X^(1/3)/B) batches. These premises concern the abstract arithmetic algorithm, not the asymptotic complexity of a particular JavaScript BigInt engine.

## Replay

```sh
node batch_control.js
node batch_control.js 1000000000000000 2
node batch_control.js 1000000000000000 3
```

The first command performs 80 full-valuation-sieve cross-checks, testing both fullness thresholds, ten endpoints through 10^6, and four batch sizes. The mixed run through 10^15 inspects 869,142 canonical oriented neighbors and returns only the reverse-orientation controls (8,9) and (12167,12168). The two-cubefull run checks the same candidate count and returns no pairs. The CLI streams hits; the test harness collects and sorts them for comparison. The bound on time matches the exponent of enumerating the cubefull endpoints, not a lower bound for all possible algorithms. There is no new cutoff, wall-clock claim, or Lean verification in this packet.
