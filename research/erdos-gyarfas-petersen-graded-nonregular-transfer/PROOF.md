# Graded fixed-point transfer for nonregular Petersen covers

**Theorem.** A finite connected Petersen cover with nilpotent monodromy of class at most d, for d=3,4,5, contains a simple power-of-two cycle if every nonabelian odd Sylow subgroup has prime greater than the threshold below. Abelian Sylow factors at smaller primes are allowed. No regularity restriction is imposed.

| Class bound d | Prime threshold | Local loop length at most |
|---:|---:|---:|
| 3 | 26 | 64 |
| 4 | 539 | 256 |
| 5 | 2,853 | 512 |

The lengths are before restoring the normal Sylow 2-subgroup. These are sufficient thresholds, not claimed to be sharp.

Remove the Sylow 2-orbit part using the [nonregular class-two proof](../erdos-gyarfas-nonregular-petersen-class-two/PROOF.md). If the remaining action is abelian use the abelian result. Otherwise, the short-theta exterior packet, applied to a nonabelian Sylow's class-two quotient, finds a T(2,3,3) with nonabelian local group K. Pass to a faithful component action in which a chosen commutator acts nontrivially. Its class D is at most d. If D≤2, the class-two result applies; otherwise select a Sylow P of K of class exactly D. Its prime p satisfies the threshold because it lies in a nonabelian Sylow of the original monodromy.

For D=3,4,5 use respectively the earlier [degree-three](../erdos-gyarfas-petersen-nilpotent-class-eight/PROOF.md), [degree-four](../erdos-gyarfas-petersen-class-ten-wide-prime/PROOF.md) or [degree-five](../erdos-gyarfas-petersen-class-twelve-wide-prime/PROOF.md) marker atlas, applied to P. Those arguments verify that some chart embeds in the actual class-D marker, which here can be P itself (the lower central quotient γ_{D+1} is trivial). Keep only the first loop of that embedded barbell. Its literal base word is the identity in the free class-D group, by its integral truncated Magnus phase and the free-group dimension theorem. Thus it closes in K itself, including the other Sylow factors. That step is not inferred from merely closing in the selected marker.

In the P action the corresponding point stabilizer is proper and has image in a line or zero modulo Φ(P), because P is two-generated and a subgroup surjecting onto the two-dimensional Frattini quotient would generate all of P. For any same-base pair of positions, the phase difference g is nonidentity in P by the embedding. If its first nonzero homogeneous degree is j, then g∈γ_j(P)⊆Z_{D-j+1}(P); the [sharp fixed-point bound](../nilpotent-fixed-point-ratio-and-cover-transfer/PROOF.md) gives fixed fraction at most (D−j)/p. In degree one, eligibility additionally requires the exponent vector modulo p to belong to the actual stabilizer line, because conjugation does not change the Frattini image. Distinct integer slopes of these bounded vectors do not merge at the stated prime thresholds. In each degree it is enough to count distinct difference words up to inversion, since inversion has exactly the same fixed set. Deduplication uses the integral free class-D Magnus coordinates; equal coordinates there imply equal evaluation in P by the dimension theorem.

Thus the coefficient of 1/p in the union bound is at most (D−1) times the largest number of degree-one differences in one slope, plus Σ_{j≥2}(D−j) times the count of degree-j differences. The replay evaluates this exactly for each chart word. A Sylow component of the stabilizer is core-free in its Sylow subgroup, so the selected P-action bound has precisely the required meaning; avoiding every collision on that component also avoids it in the product coset action. Being below p gives a collision-free starting sheet. The bound is unchanged by swapping long arms. This finds a simple dyadic lift in the original nonregular cover, without a union bound over other factors.

Run `python proof_verify.py` alongside the linked literal packets. It reconstructs every coordinate, checks the lengths and closure, and independently derives all degree counts. This is a graded transfer, not an all-prime higher-class result, an unrestricted Erdős–Gyárfás solution or an end-to-end Lean proof.
