# Odd soluble groups with Fitting quotient length at most two

For fixed odd n ≤ 2^m and m ≥ 75, every pairwise nonisomorphic family of finite soluble groups of order n whose Fitting quotient order has one or two prime factors with multiplicity is strictly smaller than the constructed dyadic family of order 2^m. The Fitting quotient order can vary across the family; squares and a shared prime with the Fitting subgroup are allowed.

The source derives the upper bound q^3 for soluble groups of quotient order q with two prime factors, using actual prime normal kernels and prime quotients. No group catalogue or order-pq classification premise is used. This does not formalize indices of length three or more, lower exponents for the new composite types, or the full conjecture.

For the exact build, use the toolchain pinned by the [prime-index prerequisite](../erdos1160-lean-prime-fitting-index/README.md), set LEAN_PATH to include its package directories, and run `bash replay.sh` from this directory. The wrapper checks the prerequisite manifest and rebuilds both the prerequisite chain and the new module in a fresh directory. The accompanying log contains the separately compiled audit and expected axioms.
