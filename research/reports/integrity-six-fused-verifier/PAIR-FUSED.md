# Reuse exact suffix counts after resolving a comparison

This is a verifier improvement inside the 1/3–2/3 research, not
a new conjecture case. For a predecessor-mask instance, it computes
exactly the same totals and chooses the exact same witnesses in the
same deterministic order as the [unfused verifier](literal-pair-baseline.cpp).
No active or already completed census is replaced by this code.

For a set S of remaining vertices, let T(S) be the number of ways to
finish any valid prefix with exactly those vertices remaining. It is
the ordinary exact minimum-deletion recurrence, memoized once per
poset. Fix a pair a,b and let A(S) count suffixes where a is removed
first, for states still containing both. Removing an available a
contributes T(S−a); removing b contributes zero; any other minimum
contributes A(S−x). This partitions all orders by their first
vertex, and before the first marked label there is no additional
history to know. In particular every unrestricted state used after
removing a was already traversed by the original T recurrence.
Only states still containing both need an orientation-specific memo.
[StopBefore.lean](StopBefore.lean) verifies that stopping at the first
marked label is equivalent to comparing their exact list positions.

Both implementations check the same sign and thirds inequality on
the same exact integer counts. The fast machine-integer code handles
orders at most 33 with enough room for every count and its tripled
comparison; order 34 uses GMP. The checker is deterministic; it does
not change the witness ranking, enumeration, or cutoff.

## Measured replay

On 112,000 rows sampled from four already audited terminal shards
(zero-split-13-2, zero-split-82-18, chain-third-0-80-17-59,
and chain-second-1-77-17, the first 28,000 rows each), both
programs ran 513,675 orientation queries and wrote 112,000 witness
lines. Outputs were byte-identical even with assertions enabled
for the new program. The observed Bakkie times were:

- Same release flags C++20, -O3, -DNDEBUG: baseline user CPU 83.59 s;
  fused user CPU 16.01 s (5.22× on these sampled streams).
- New verifier with assertions enabled: user CPU 16.28 s, identical.
- Independent order-34 fixture: both return the only incomparable
  pair (16,17) with total 2 and oriented count 1.

The sample's common output SHA-256 was
4ac134bc150f5b244b96f9e0b615eb54dc07769ff0fcfad0b4728eb80843a9c0.
These are measured local results, not a claim that every shard's
overall generator + verifier time improves by this amount.

Run bash verify-pair-fused.sh in the pinned repository to compare
both verifiers on the included deterministic fixture generator
and run the Lean check. An optional path to an independently audited
raw row file makes the script compare both verifiers on that corpus.
The 112,000-row timing sample is not bundled here. No completeness
of the larger four-anchor census is implied.
