# End-to-end exact mixed search without an integer-programming oracle

The finite mixed search in [MIXED-LATTICE.md](MIXED-LATTICE.md) also admits a direct [LLL](https://doi.org/10.1007/BF01457454) implementation. Replace the affine-span step by one certified short normal vector. This keeps exponent 159/482: the required tightening of the volume depends only on the fixed dimension, so it shrinks every admissible block length by at most a constant factor, with the same direct-scan fallback. The continued-fraction and batched tail phases are unchanged.

## A short normal gives a single integer affine value

Write a rational affine box as p+M[0,1]^D with invertible rational M whose columns are its edge vectors. Its volume is V=|det M|. Clear denominators in the row basis of M, apply ordinary exact LLL with parameter 3/4, and undo the common scale. The first reduced basis vector v is a nonzero integer row combination λM. If b_i* are the Gram–Schmidt vectors of the reduced row basis then ||b_i*||² ≥ (1/2)||b_(i−1)*||². Multiplying gives
```
||v||_2 ≤ 2^((D−1)/4) V^(1/D),
||v||_1 ≤ sqrt(D) 2^((D−1)/4) V^(1/D).
```
Require V≤1/(2^(D²) D^D), which makes the last width strictly less than one. For any box point z, λz lies in the explicitly computable rational interval
```
[ λp + sum(min(0,v_i)), λp + sum(max(0,v_i)) ].
```
If it contains no integer, the box has no integer point. Otherwise every integer point lies on the affine hyperplane λz=k for the unique integer k in that interval. The checker recomputes the entire normal vector, interval width, and integer cut over exact rationals before trusting any LLL output. It then eliminates x exactly as in the earlier proof and tests every rational integer root against the original equation.

The runnable coefficient precision is tied to the local dyadic Q. If f(y₀+h)=f(y₀)Σ R_i h^i, the Cauchy estimate in the main proof and f(y₀)≥√(7/8)P give |R_i|≤6(4/Q)^i. An actual lattice block has Q≥8. The exact rational approximation to f(y₀) from below and separate rounding of each coefficient use scale at least 4096 Q^(d+1), so every coefficient error is at most 7/scale. Multiplying by h^j and summing all terms costs at most 7(d+1)H^d/scale, safely within the slack in the strip radius C_d P₀ H^(d+1)/Q^(d−j+1). The exact-width check verifies the affine cut; this separate estimate is what proves actual solutions stay in the rational box.

All integer basis operands have O(log X) bits for fixed d,s; the shortest-row guarantee and bit-polynomial LLL mean polylogarithmic cost per block. The additional volume multiplier affects only the constants in choosing H, not the bit exponent. No approximate feasibility oracle is needed.

## Reproduce the reference

The Python driver uses SymPy for exact polynomial arithmetic. The optional C++ backend uses GMP rational arithmetic for LLL; its first row coefficients are checked in Python so an invalid or too-wide result cannot silently certify a box. To use the portable exact Python LLL fallback rather than the optional C++ backend, omit the environment variable. It can be substantially slower. A block shorter than sixteen positions is scanned directly, which changes only a constant factor. For larger blocks, the driver first tries exact tangent normals from rational slope convergents, and the backend can return any sufficiently narrow integer row early. Both are optional ways to shorten computation; the verified normal and root checks are unchanged. Some versions of SymPy's pure-Python MPQ rounding need a local exact-floor workaround; the script applies it only during its isolated call.

```sh
g++ -O2 -Wall -Wextra -Werror mixed_exact_lll.cc -lgmpxx -lgmp -o mixed_exact_lll
MIXED_FORCE_LLL=1 MIXED_LLL_BACKEND=./mixed_exact_lll python mixed_lattice_lll.py
MIXED_LLL_BACKEND=./mixed_exact_lll python mixed_lattice_lll.py 1000000000000
```

The exact C++-backed replay passes 50 complete small-cutoff/orientation comparisons under five kernel partitions, 40 independent fixed-pair scans, and recovers known positive points in actual LLL blocks of dimensions 3, 5, 11, and 32. The dimension-32 case uses a six-position block with verified width less than 0.001. Three further 32-dimensional blocks with canonical mixed kernels (A,B)=(1,16),(8,1),(27,32) agree with brute scanning over 29, 51, and 82 positions. At X=10^12 and X=10^15 the whole reference independently matched the batched endpoint method: no forward witness, least reverse pair 8,9. These are correctness controls. The reference exercises all three phases, but uses ordinary library arithmetic and no tuned crossover; it is not a claim of a practical performance gain, a stronger cutoff, Lean verification, or a resolution of the infinite question.
