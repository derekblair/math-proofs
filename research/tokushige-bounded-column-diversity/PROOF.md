# Tokushige's simultaneous-band condition for bounded column diversity

**Theorem.** Let n=3k+1. Given an ordered list of n ternary centers, subtract the first center coordinatewise from the whole list. Group the coordinates by their full normalized column signatures across every center. Write n_t for the sizes of the occupied classes and set R=Σ_t(n_t mod 3). If R≤31, the full simultaneous-band condition holds. In particular, this proves the condition in every dimension for lists with at most 16 distinct normalized column signatures.

This is a restricted all-dimensional theorem, not the unrestricted conjecture and not a Lean formalization of the needed finite cases. Full column signatures matter: grouping only by the first three centers does not generally make every later center constant on each group. No priority claim is made.

## Proof

In class t put aside r_t=n_t mod 3 coordinates. Partition the other n_t−r_t coordinates in the class into triples. Let Q=Σ_t floor(n_t/3), so n=3Q+R. In each triple assign the tested word one 0, one 1, and one 2. Every normalized center is constant on the class. Hence for every center and every difference symbol, each filled triple contributes exactly one occurrence of that difference. Across all removed positions the contribution is exactly Q to every color count.

Since R≡1 modulo 3 and R≥0, R=3j+1 for some 0≤j≤10. Restrict the first R centers to the residual coordinates in their original order. The finite residual statement at j gives a single residual word with the three requisite counts in the intervals [j+1−i,j+i] for positions i=1,…,R. For i>R the same residual bounds hold automatically, since each count lies from 0 to R, the lower interval endpoint is nonpositive, and the upper endpoint is at least R. Adding the Q occurrences from the removed triples translates each interval to [k+1−i,k+i], since k=Q+j. Translating back by the original first center preserves all differences.

If there are at most 16 occupied classes then R≤32; together with R≡1 modulo 3 this forces R≤31. The residual condition itself also covers some lists with more than 16 signatures.

## Residual inputs and independent controls

- R=1 is immediate.
- For R=4,7,10,13,16, the existing worst-shift union method of [HB7](https://ideosphere.ai/papers/hamming-burn) proves the result. The two supplied replays independently reproduce its exact positive slacks. Normalize the first residual center to zero; the initial balanced shell has three cyclic phases. For each later index and every center histogram, count violations by either a 3×3 contingency table or direct coordinate dynamic programming. Maximizing the violation count separately at each index yields a total below the shell mass. The exact slacks are 33, 429, 5,793, 68,697, and 374,163.
- R=19 is the exact k=6 theorem in the [published k=6 preprint](https://hexagonmath.org/2611.01429v1).
- R=22,25,28 are the exact k=7,8,9 statements in [PR #296](https://github.com/derekblair/math-proofs/pull/296).
- R=31 is the exact k=10 statement in [PR #297](https://github.com/derekblair/math-proofs/pull/297).

Primary problem source: [Tokushige, section 3.2](https://arxiv.org/abs/2406.19945). The ordinary burning number does not substitute for any of these stronger finite band inputs.
