# Signed Poisson split-cache replay

The quotient/remainder binary exponential variant was replayed independently as integer C++/GMP. It generated the same 1,847 adjoining intervals as the uncached route and passed all 62,798 directed checks (17 rates and two signs per accepted interval). The minimum integer margin was 193160811768 at scale 2^56. The endpoint-only SHA-256 exactly matched the uncached TSV:
`2bab0f4cc86034875d5742b314b79a8a7fa223e2ba2da4ae9d6959b96986b53a`.

Compile `poisson-split-cache-cover.cpp` with `g++ -std=c++17 -O3 ... -lgmpxx -lgmp`, then run the binary as `./cover 32768 65536 < poisson-split-cache-rates.tsv > cover.tsv`. The adjacent Python generator reproduces the checked input byte for byte (SHA-256 `dfacf07c0bbabcf734a4b3caad146023109dcbbd64175d47e665f35584130d85`). The last line is the summary and is not part of the endpoint hash. Expected summary:

```
Q=32768 K=65536 boxes=1847 tested=3693 depth=21 minslack=193160811768 guards=62798
```

This is an external exact replay, not a Lean check of all boxes. Neither this replay nor the Poisson branch alone closes the complete one-sided Lean theorem. The finite-binomial census still needs full Lean replay.
