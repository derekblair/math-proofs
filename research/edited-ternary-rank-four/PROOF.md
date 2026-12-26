# Exact rank-four dense algorithm for edited ternary addition

**Theorem.** In the edited ternary addition problem, with arbitrary lists of size at most n and dimension d=O(log n), one can count all realized outputs and find an exact witness in soft-O(n+4^d) bit time and soft-O(n+4^d) working bits. In particular, at d≤log_3 n+O(1) this is soft-O(n^(log_3 4)), about n^1.262, with no affine, noise, or arithmetic-defect promise. It is truly subquadratic on every range d≤(2−ε)log_4 n for fixed ε>0. The theorem does not give a truly subquadratic bound at all logarithmic dimension constants.

The literal rule is T(a,b)=(a+b) mod 3 except T(0,0)=3. For a single coordinate, take arbitrary weights A_i,B_i with i=0,1,2, and let C_j be the four output weights. Set ω²+ω+1=0. For k=0,1,2 put
```
P_k = (sum_i A_i ω^(ki)) (sum_j B_j ω^(kj)),
P_3 = A_0 B_0 .
```
The three ordinary cyclic-convolution counts are Q_t=(P_0+ω^(−t)P_1+ω^(−2t)P_2)/3. The edited counts are precisely (Q_0−P_3,Q_1,Q_2,P_3). In matrix form, use the forward 4-by-3 map F with rows (1,1,1), (1,ω,ω²), (1,ω²,ω), (1,0,0), and the scaled inverse/output 4-by-4 map
```
R = [ 1  1   1  −3 ]
    [ 1  ω²  ω   0 ]
    [ 1  ω   ω²  0 ]
    [ 0  0   0   3 ] .
```
Then three times the edited product is R applied to the pointwise product of F(A) and F(B). This is four bilinear rank-one terms over Q(ω). Four is also minimal over that field: every output slice is nonempty with disjoint support, so the local matrix flattening along the output coordinate has rank four. Minimality is only a local tensor statement, not a lower bound on deciding a sparse instance.

For dimension d, use input indicator arrays of length 3^d and the maps F^(⊗d) and R^(⊗d). Compute each tensor map one axis at a time. The largest intermediate array has length 4^d, and each axis performs only constantly many operations per cell. Multiply the transformed inputs pointwise once. The final array is exactly 3^d times the counts of pairs (a,b) giving each four-symbol output under the edited coordinatewise rule. Use pairs of integers to represent u+vω; no floating point or cancellation tests in an approximate field are needed. Coefficients have O(d+log n) bits: each axis multiplies the absolute coefficient sum by a constant at most, and the pointwise multiplication only doubles this logarithmic bound up to a constant. Thus the full transform takes soft-O(4^d) bit operations for d=O(log n); building the arrays and reading the allowed outputs costs soft-O(n+4^d).

For decision, check the count at every label supplied in C. To recover a witness, retain any label with positive count, halve A and recompute its count, then continue with a half whose count is positive. After O(log n) contractions, a is known and b is determined coordinatewise by the projection of c to F_3 minus a. Verify the literal edited rule and list membership. This uses the same soft time bound. The trivial quadratic scan remains available when 4^d is larger.

This is an ambient-dimension guarantee for the [edited representative in Majdoddin, Proposition 20.15](https://arxiv.org/html/2610.17420v1#S20.SS5), not a claim to improve the coset algorithm at every dimension. It bypasses the [one-group-equation obstruction](../edited-ternary-group-screen-barrier/PROOF.md) because the method sums four weighted rank-one quantities and subtracts the exceptional contribution, rather than retaining triples satisfying group equalities. An optional sparse-output fibre scan below uses a different, space-light route.

## Optional space-light fibre scan

For a supplied output c, the local number of feasible a digits is 1 for c_i=3, 2 for c_i=0, and 3 for c_i=1 or 2. Each feasible a then determines b uniquely. Let w(c)=∏_i |fibre(c_i)|. Enumerate that Cartesian product or scan the smaller of A and B, whichever is cheaper, with deterministic dictionary membership for the other input. The time is soft-O(n+Σ_c min(|A|,|B|,w(c))). In particular, the exact pth moment over distinct output labels is (1+2^p+2⋅3^p)^d, so Hölder gives soft-O(n+n^(2/3)63^(d/3)) for p=3. It has soft-O(n) working bits for d=O(log n). At d≤log_3 n+O(1) this is about n^1.92375: less fast than the rank-four method there, but with smaller memory and a more useful data-dependent bound on sparse output fibres. On the 729-input projected-injective NO fixture it examines 5,432 local candidates instead of 38,637 projected arithmetic triples.

Run `python verify.py` and `python fibre_scan.py`. The exact rank-four controls include 330 literal full-output/orientation cases, all output counts on complete cubes through dimension six, and three dense rejected-alias NO fixtures. The fibre scan has 2,200 literal comparisons and 54 exact moment identities. The analysis is not a Lean proof, a wall-clock benchmark, or an unrestricted general 3SUM speedup. This is an independent algebraic derivation of a scoped algorithm, not a priority claim.
