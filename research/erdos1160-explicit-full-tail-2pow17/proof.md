# Erdős #1160 full explicit tail at a ≥ 2^17

For every integer a≥131072, g(3·2^a)<g(2^(a+2)). This lowers the proved explicit 2^18 and 2^20 endpoints; it is not a first eventual theorem (see [Li–Qiao v3](https://arxiv.org/html/2610.14509v3)) or a Lean formalization. It says nothing about the remaining finite gap.

Use the sealed 2^18 proof SHA cff4cd0aefbff710a208c8748b797c1ef743ecf71cae9f2a203ad4f57942bb49, including its 2^20 structural and BNV dependencies. Keep its BNV small cubic 9/125 and error coefficient 9/20, large cubic 2/27 and error coefficient 5/4, presentation accounting, exact rank mark formula (for both source branches), receiver existence/collision conditions, clean target supply, and rank-wise allocation. The inherited group thresholds remain satisfied (a≥240, k≥79, actual centralizer exponent c>4a/5−1≥6^6). Only numerical inequalities below change.

## Middle

Increase the low endpoint to ρ₀=2/125. On the middle band r/a∈[ρ₀,1/10] the 2^18 cubic D is increasing, and u=c/a≤121/125. Since a^(1/3)≥507/10, small-head net error is at most E(u)=(9/1014)u²−(7/3375)u³, increasing in u∈[0,1]. Large-head normalized error is at most 5/(4·362), using √a≥362. The exact checker proves D(ρ₀)−max(E(121/125),5/(4·362))>1/8500. Thus the middle remainder log is at most (2/27−1/8500)a³+11a². High defect r≥k/10 retains its old theorem.

## Low funding

Use b=a−2r, l=2r+2, mark exponent Mlog=r²(b+j*)+jb+2r²d+r³/4+2r²+d+3+2log₂(a+1), j≤j*≤min(b,2r²), and supply r d²−2lb−l²−3. Let B(r,ρ)=ρ/4+2/a+(9/8+3/a)/r², the upper on the last four mark terms after division by r²a (use d≤a and log₂(a+1)≤a/16). For r≥4 the supply loss ratio is at most 5/r+10/a.

For 2≤r≤2√a, B≤1/2. If r<128, retain the 2^18 funding threshold d²≥max(8ra,32a) and its justified short margin. Otherwise Mlog≤(9/2)r²a+2r²d by separating the rank term and fund at d²≥5ra. At the boundary d₀/a≤167/1000 and d₀≥r; the ratio of supply minus mark is at least 5−2(167/1000)−9/2−5/128−10/a>1/10 as rd²−2r²d increases thereafter. This exceeds log₂(a+2)/(r²a). In either case unfunded d/a≤167/1000 by the maximum of sqrt(1024/a) and sqrt(10/√a). Count raw base and full mark by ((167/1000)(833/1000)/2)a³+26a², using the short cap (13/2)r²a even here.

For 2√a≤r≤ρ₀a, use the following thresholds and mark intercepts, so Mlog≤H r²a+2r²d and fund d²≥A r a. Each Z is a rational upper on d₀/a.
| ρ band | H | A | Z |
|---|---:|---:|---:|
| up to 1/100 | 23/10 | 27/10 | 33/200 |
| 1/100 to 7/500 | 205/100 | 245/100 | 186/1000 |
| 7/500 to 2/125 | 199/100 | 239/100 | 1956/10000 |

For the first row, r≥724 and jb≤a²≤r²a/4; simply use 2+1/4+B≤H. For the other rows with lower endpoint L, use b,j*≤(1−2L)a and jb≤a², hence 2(1−2L)+1/(L²a)+B(r,ρ)≤H. Use r≥1310,1835 respectively for B and for the supply loss. With the indicated endpoint maxima Z, all three ratios A−2Z−H−5/r−10/a are positive with slack×r²>1, hence available log margin>a≥log₂(a+2). The receiver's good form hypotheses always hold because d²≥32a and 15a≥l+2. The monotonic d check is as in 2^18, since d₀≥r.

For each unfunded long row put y=√(Aρ), v=1−2y²/A. Raw log/a³≤yv(v−y)/2; as in 2^18 it is increasing over the whole row, since its doubled derivative is ≥v_min²−2Z−(8/A)Z²>0. At upper endpoint U use v_min=1−2U in the endpoint value and round y up to Z using Z≤v_min/2. Add (H+2Z)U² for marks. The exact checker proves these all and the short bound, with 2/a²+1/a³ categorized overhead, lie below (37/500)a³ uniformly.

## Join

Both analytic middle and absolute low bounds now hold for all a≥2^17. The old-four absolute, high-defect, and clean lower estimates stay unchanged; in each of the four comparisons, dividing the clean-minus-upper exponent by a² gives positive affine growth plus inverse terms of decreasing magnitude. At the endpoint the checker verifies all four margins exceed one after normalization. Factors and disjointness then follow the exact rank-wise argument in 2^18: funding at d²≥32a retains old-four surplus, max of sufficiently factored same-rank pool sizes covers sum, clean residual one demand, separate split-marker injection and unused cyclic target. No rank-supply overlap is counted twice.

The checker uses exact rational arithmetic. It is not a group enumeration, an interpolation from finite exponents, or a Lean proof.
