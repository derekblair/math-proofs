# Five terminal lengths for every half-size Erdős–Gyárfás two-pole

Suppose a smallest graph of minimum degree at least three with no cycle of length 4, 8, 16, ... has order N. Let H be a connected simple graph of order h with no such cycle, two specified degree-two terminals, and all other degrees at least three. **If 2h ≤ N, then at least five distinct lengths of simple paths between its terminals occur.** H need not be a subgraph of the hypothetical counterexample.

[Proof and completeness argument](PROOF.md) · [Geometry for the exactly-five case](EXACT_FIVE_TRANSFER.md) · [Previous arithmetic chamber](../erdos-gyarfas-five-terminal-lengths/PROOF.md).

Replay from a clean directory using Python 3 and a C++20 compiler:

```sh
sha256sum -c SHA256SUMS
bash replay.sh 3 native
# The exact path and cycle checker can alternatively run in Python:
# bash replay.sh 3
```

The new chamber yields 3,662 supported length profiles. Endpoint and contact capacity exclude 2,638; weighted representative cover search excludes the remaining 1,024 (85,718 states). The disjoint previous chamber excludes a further 402 (18,573 states). In particular the exactly-four obstruction cannot occur even at the previously uncovered equality boundaries. This is not an Erdős–Gyárfás resolution; the main bound is computer-assisted and is not end-to-end verified in Lean.

## Related work

Ducoffe and Dumitru, [*Towards a more structured search for Erdős–Gyárfás counter-examples*](https://arxiv.org/abs/2609.28594), establish the structure of least counterexamples. Recent independent working notes formalize two-copy sum tests and an equivalent longest-path reformulation ([iis:2612.00582](https://isitsolved.com/journal/2612.00582/a-lean-formalization-of-iis-2611-00573-and-a-path-length), [iis:2612.00613](https://isitsolved.com/journal/2612.00613/a-lean-formalization-of-iis-2611-00573-and-an-exact-two-copy)). The result here bounds the number of distinct lengths without requiring the pole to be a side of an actual cut. Neither of those Lean receipts is verification of this cover proof.
