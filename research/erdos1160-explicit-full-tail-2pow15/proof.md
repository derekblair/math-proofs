# Erdős #1160 full explicit tail at a ≥ 2^15

For all integers a≥32768, g(3·2^a)<g(2^(a+2)). This lowers the previous explicit cutoff by a factor of 32 relative to 2^20. The eventual comparison itself is due to [Li–Qiao v3](https://arxiv.org/html/2610.14509v3). Neither a close of the finite gap nor a Lean formalization is claimed.

Inherit the structural and rank-supply proof of the sealed 2^17 tail (proof SHA 6259a7619303c02c21af0c0097259feaa996134944ac0d4ec20ddc3dc40065ae), with 2^18 and 2^20/2^22 dependencies. Unchanged: the two coprime source branches, relative count, mark exponent, clean dyadic, old-four, split-marker and cyclic target, and high-defect class. The 6^6 centralizer-size requirement in the old tail only compared its two BNV error terms to a common m^(8/3) bound; it is not needed when using separate errors as below. The relative count k≥79, high-defect a≥240, and BNV m≥256 hold at a≥32768 (middle m=c>4a/5−1).

## BNV sharpened block and cubic constants

Use the small/large block formulas of the existing BNV appendix analysis. Denote normalized head x=R/m, and W,V the block target dimensions as in that proof. Split at x=11/20, not 3/5.

For the small block bound, replace the crude W² cost to choose each containing p-subspace by the Gaussian upper p(W−p)+2≤W²/4+2 bits. This choice is legitimate for every exact p=w−v+2f when v>2f; if v≤2f, the original trivial estimate applies. The previous bound on the number of choices of pairs of coordinate blocks, (121/72)R^(2/3), is unchanged. Thus the error from the block method is at most R^(8/3)+(121/288)R^(2/3)W²+4m^(2/3). The latter term fits in the spare m² beyond the eight presentation terms (where R≥8); the separate R<8 direct-map error still uses that same one m² rather than adding another. Equivalently, before that spare quadratic term, the small-head error is at most m^(8/3) x^(2/3)[x²+(121/288)(1−x)²]. The derivative quadratic from the 2^18 proof has negative discriminant for 121/288, and evaluating at 11/20 gives <27/100 by cubing.

The small-block cubic bound for x≤2/7 remains 1/16 as previously shown. For x in [2/7,1/2], use the earlier bound F(x)=[x²+(1−x)²]²/[8(1−x)]. Its derivative has the sign of −6x²+10x−3, strictly increasing in this interval; the maximum is therefore at one endpoint, and both are ≤1/16. For 1/2≤x≤11/20 the earlier v-terms are nonpositive; the maximum head cubic is x²(1−x)/2≤1089/16000, which is also ≥1/16.

For x≥11/20 the large-block cubic remains ≤2/27: the coefficient of v is bounded by [(1−x)²−3x²/4]/2<0, so maximize at v=0. In its square-root block error, R²√R+(3√R+2)VW/2 is at most m^(5/2)[x^(5/2)+(3/2)√x(1−x)²]+m²(1−x)². The bracket is ≤x+(27/40)(1−x)≤1 and the last term fits in the spare quadratic allowance. Thus retain +9m² overall, plus the previously separate abelian extra bit, using small cubic1089/16000 and error (27/100)m^(8/3), or large cubic 2/27 and error m^(5/2).

## Middle

Use ρ₀=29/2000 as the cutoff r/a. The same D(r/a) is increasing up to 1/10. For a≥32768 one has a^(1/3)≥32 and √a≥181. With u=c/a≤971/1000, the excess over 2c³/27 in the small branch, normalized by a³, is at most (27/3200)u²−(2/27−1089/16000)u³. For u≤4/5 drop the negative term; for u≥4/5 bound the positive part by its value at 971/1000 and the negative part by its value at 4/5. Both give ≤27/5000. Large excess is ≤1/181. Exactly D(ρ₀)−max(27/5000,1/181)>1/2400. Including the unchanged 11a² lower-order sum, the middle log upper is (2/27−1/2400)a³+11a².

## Low rank funding

As in 2^17, the mark contains r²(b+j*)+jb+2r²d and four remaining terms bounded by B(r,ρ)r²a, with B(r,ρ)=ρ/4+2/a+(9/8+3/a)/r². Write H for the intercept after taking out the explicitly retained 2r²d; receiver uses d²≥Ara and rational cutoff upper Z≥√(Ar/a). For r≥4, the ratio of supply loss to r²a is ≤5/r+10/a, so the monotonic bound from 2^17 leaves A−2Z−H−5/r−10/a. All rows below have positive slack whose product with r² exceeds one, so they provide at least a excess bits for sharing.

For short r≤2√a with r<128 retain d²≥max(8ra,32a), the old (13/2)r²a mark and its exact surplus. All unfunded such ranks satisfy d/a<178/1000. For the other short rows use:
| r interval | H | A | common Z |
|---|---:|---:|---:|
| 128 to √a | 9/2 | 5 | 178/1000 |
| √a to (3/2)√a | 301/100 | 7/2 | 178/1000 |
| (3/2)√a to 2√a | 246/100 | 285/100 | 178/1000 |

Indeed r²(b+j*)≤2r²a, and jb≤min(2r²a,a²), giving ratios 2, 1, 4/9 for jb in the three rows. Take r lower bounds 128,181,271 when checking B and losses. The checker verifies the given common Z from the upper bound on r/√a in each row. For unfunded short the raw cubic plus mark is at most [Z(1−Z)/2]a³+26a² with Z=178/1000, using the full short mark cap (13/2)r²a.

For long 2√a≤r≤ρ₀a use:
| ρ=r/a interval | H | A | Z |
|---|---:|---:|---:|
| up to 11/1000 | 226/100 | 267/100 | 172/1000 |
| 11/1000 to 13/1000 | 222/100 | 265/100 | 186/1000 |
| 13/1000 to 29/2000 | 214/100 | 256/100 | 193/1000 |

At each lower endpoint L, use r²(b+j*)≤2(1−2L)r²a and jb/r²a≤min(1/4,1/(L²a)), with 1/4 alone at L=0. Use r lower bounds 362,362,425. The checker proves each intercept from these formulas and B. For unfunded ranks use the same monotone endpoint envelope from 2^17: y=√(Aρ), v=1−2y²/A, normalized raw yv(v−y)/2; derivative sign positive by v_min²−2Z−(8/A)Z²>0. At endpoint U the combined cap is Z(1−2U)(1−2U−Z)/2+(H+2Z)U². Short/long maxima plus the outer 2/a²+1/a³ term lie below 37/500. Every funded d still satisfies d²≥32a so receiver existence, old-four slack and overlap accounting are unchanged.

Finally, normalized clean-minus-upper logs for the four absolute remainders (middle, low, old-four, high-defect) exceed one at the endpoint and increase as in 2^17. Using the old rank-wise factor sharing, the disjoint split-marker target and unused cyclic target proves the stated strict whole comparison. This checker is exact rational scalar arithmetic, not a group enumeration or a Lean proof.
