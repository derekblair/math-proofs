# Exact distance join for a pair of projected channels

The two selected support masks F and G partition the quotient into
their intersection, their two differences, and their common exterior.
The fibre type fixes the size of each part except the free exterior.
Once F is anchored, enumerate only G = (F minus O) union I, where
O lies in F and I in its complement, and their sizes are the two
required differences. For each such neighbour, check exact membership
in the complete second-channel support bank. When the bank is smaller
than that neighbourhood, scan it instead. A costly second bank uses
the original one-anchor path. No search truncation is introduced.

[Lean](RankSevenDistanceJoin.lean) proves the pointwise recovery and
uniqueness of the disjoint removal and insertion sets. The C++
implementation queues unsigned-pass layouts before building the
phase banks, then runs the existing full vector lift. The differential
replay agrees on 65 exact profiles, including five with nonzero
projected matches and no physical survivor. The associated row-24
ledger preserves another batch of exact middle-cardinality scope
results, with exact profile IDs and phase counts. It does not close
row 24 or prove the search end to end in Lean.

Build the solver with a C++20 compiler. To repeat the differential
driver, generate the configurations for rows 24, 14, 16 and 26
using planes (1,2), (6,10), (8,17) and (6,66), respectively, and
run `python3 validate-distance-join.py`. The report uses the
previous row-24 frontier tables as reference for 60 scopes.
