# Common-base sufficiency and an irrational-slope obstruction

2026-12-03 supplement to [common spectral scale corridors](GOLD-PISOT-CORRIDORS.md). An algebraic common base suffices without any Pisot hypothesis. Conversely, explicit low-degree posets have two commuting period matrices with a common Perron eigenvector, but their exact **specified-query** success sets are not Presburger-definable when their two ratios are incommensurate.

## Why arbitrary common algebraic bases work

After the marked period decomposition and normalization used in the preceding report, any target inequality has sign Σ c_i ρ^e_i with a fixed 0<ρ<1, fixed real algebraic coefficients c_i and integer linear exponents e_i. A supplied common ρ and algebraic representation suffice. Sort exponents and scan. Once the normalized prefix A at the current exponent is fixed, check A=0 exactly. If zero, discard it at the next gap. If nonzero, choose a branch-specific integer G such that ρ^G Σ|c_i|<|A|; the choice is computable with exact algebraic comparison. A gap at least G then gives the sign of A. Otherwise the finitely many smaller exact gaps give fixed successors ρ^(-g)A+c_next. Each recursion consumes a term, so the tree is finite even when no uniform norm gap is available before branching. The leaves give Presburger sign cells. This argument applies to all algebraic coefficients from the normalized diagonalizable transfer, not just a quadratic field or primitive two-state representation. The same query-position projection obtains exact witness-existence failure sets for fixed repeated templates, not for arbitrary variable-order words.

## Physical two-scale example

Use 2m blocks A on the left and 2n blocks B on the right, m,n≥1, with one bridge incomparable pair at adjoining ports and all other cross pairs forward. A is a three-element antichain with a shared port. B on six labels has predecessor masks (0,0,1,1,15,3) and ports 1 and 5. Exact port-conditional counts give

    A = [[6,2],[2,0]],    B = [[26,8],[8,2]].

Both have Perron vector (1,u), u=(√13−3)/2, and negative subdominant eigenvalues. The reciprocals of the absolute subdominant/Perron ratios are β_A=(11+3√13)/2 and β_B=(101+28√13)/3. Expand the initial vector (1,0) in the common eigenbasis. After the even powers, the normalized left and right ratios are s=u(1−r)/(1+u²r) and t=u(1−q)/(1+u²q), where r=β_A^(−2m) and q=β_B^(−2n). Write γ=log β_A/log β_B. The number γ is irrational: a rational ratio would imply β_B^a=β_A^b for positive integers a,b. The right side is integral, which would make β_B integral by transitivity, whereas the quadratic conjugate trace of β_B is 202/3, not an integer. Numerically γ≈0.56765969; no floating arithmetic is needed for that proof or the threshold tests.

### Exact Gold wedge

Use central core 0<1 with isolated 2 as both ports. Ask 0 before 2, then 1 before 2. In answer order 00,01,10,11 the weighted counts, up to a common positive scale, are (1+s,0,1,1+t). The Gold inequalities T−2Q−Q_sibling≥0 have slacks (1−s+t,2+t,s,s−t). Only the final one may fail. It holds iff s≥t, equivalently n≤γm. The construction still has other successful queries; this is not a counterexample to Golden Partition.

### One-third comparison, with an explicit one-step sandwich

Use central core masks (0,0,1,5,3,1), incoming port 1, outgoing port 4. The comparison is 1 before 0. The total row of the four port coefficients (unfiltered, first, last, both) is (42,12,15,3), and the preferred row (12,12,3,3). Thus (3Q−T)/6=−1+4s−t+st and 2T−3Q=48−12s+21t−3st>0. With a=u−s and b=u−t, the former expression is b(1−u+a)−(4+u)a, using u²+3u=1.

The deficits are a=u(1+u²)r/(1+u²r), b=u(1+u²)q/(1+u²q), so

    (q/r)/(1+u²) ≤ b/a ≤ (1+u²)(q/r).

Since 0<u<1/3, q/r≥8 suffices for the balance inequality, and any balanced comparison requires q/r>1. In detail its required b/a ratio is (4+u)/(1−u+a), which is between 4+u and (4+u)/(1−u), and (1+u²)(4+u)/(1−u)<8. The allowed n form an initial segment since increasing n decreases b. As β_B²>8, their largest value, or zero for empty, is between max(0,floor(γm)−1) and floor(γm). This gives an exact one-step bound on the moving boundary.

Both constructions are connected in incomparability, have maximum incomparability degree at most five, and satisfy transitivity because the missing cross comparisons are bridges between extremal endpoints. A nonsemilinearity proof applies to both success sets: their vertical fibers are finite and their upper asymptotic slope is γ. If one were a finite union of linear sets, every nonzero generator would have positive first coordinate (a vertical generator gives an infinite fiber). The maximum of all rational generator slopes would be an asymptotic upper bound and would be attained along one generating ray, a contradiction. A bounded linear set cannot change this slope. By [Ginsburg–Spanier](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p06-p.pdf) this obstructs a Presburger description of these particular marked predicates. It does not imply undecidability or nonsemilinearity of the full existential witness property.

Run node check-incommensurate-bridge.js. Exact transfer verifies 25,600 parameter profiles per threshold, including the necessary/sufficient comparison ratio tests in Q(√13), and agrees with independent literal ideal counts on 18 full posets, also checking degree and transitivity. The common-base generalization and irrational-slope proof are written, not end-to-end Lean checked. No priority claim.
