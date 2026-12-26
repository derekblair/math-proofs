# Exact signed suffix recurrence for one Walsh frequency

The existing early suffix check tracks the remaining number of
points, outside quota and XOR key but ignores permitted signs. At
one selected Walsh frequency, also track the exact number of
disagreements. At a selected point each permissible sign contributes
zero or one to the count. A completion exists exactly when the
skip branch or an allowed take branch reaches the required budgets
and XOR key. This can reject a right prefix whenever the reachable
suffix states are disjoint from the left states that pass that
frequency and have enough outside capacity.

Min11SignedPivot proves both directions of the selection recurrence
for arbitrary point lists and sign options, and proves the rejection
rule. Lean 4.34.1, trust zero and warnings as errors passed; only
propext and Quot.sound were printed. An independent explicit
enumeration on small signed sets matched 15,280 exact masks and
2,504 joins, including 1,471 misses. These are implementation
controls, not results on the original conjecture.

The additional count dimension has a memory and lookup cost.
The gate is not enabled in the native search. Next compare it on
a representative shard; if it skips nominal pairs before their
counter increment, compare semantic survivors and pins rather
than interpreting raw counters as comparable.

The included native prototype compiles but has not yet passed an
end-to-end replay comparison. It is disabled unless explicitly
selected and is excluded from the coverage ledger.
