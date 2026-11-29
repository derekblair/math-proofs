# Further mixed split-six balance: small baseline mass and private cohorts

For a unilateral cap-two triple, use the canonical majority order 0<1<2 if there is no strictly balanced internal pair. The majority order is transitive: a directed triangle could have at most two of its comparisons forward in any order, and some of the six designated orders have strictly fewer. Let p be the probability that label 2 precedes at least one lower distinguisher, and β the probability all three follow all lower distinguishers. Then:

- For arbitrary neutral relations, **p<5/24 if M=6/β≥2500**.
- Under a private-cohort and common-gate condition below, **p≤8/45** for every β.
- With no neutral outsiders there is an additional true-moment inequality, independent of the preceding conditional theorem.

Either pin bound combines with the [strict 1/8 bound on a sole-pair opposite block](balance-unilateral-triple-pin-bound.md) to give a strict central comparison in the indicated mixed split-six cases. The cross bias equals the probability that at least one central boundary label is pinned, and we use only a union bound (not positive correlation). The general interval 21<M<2500 for arbitrary geometry is unresolved; [M≤21](balance-unilateral-pin-medium.md) was previously settled by an exact certificate.

## 1. Arbitrary neutral structure when M≥2500

Use the true [marked-gap moments](balance-unilateral-triple-pin-moment-cone.md), normalize C=1 and write S_i=1+L_i, W_ij=S_i+D_ij, F_i=Σ_{j≠i} W_ij, Q_i=S_i+A_i, q_i=√Q_i, and q_ij=√(1+P_ij+K_ij). The total is M=ΣF_i; the unnormalized pin mass is P=D02+D12+F2−2. Minority bounds give S0+D02+F2≤M/3 and F1,F2≤M/3. Use W_ij≤Q_i, D_ij≤2√(A_i K_ij), A_i≤(S_i+1)^2, fixed-first competition D_ij D_ik≤S_i², and S_i≤2q_i−1. The harmonic inequalities give 1/q_X+1/q_Y≥1 for disjoint type scopes, and 1/q_i+1/q_j≥1/q_ij for two label stars.

**Wrong high pair.** If q_02≥10 or q_12≥10 then the complementary row F_k≤200/81 and the other pair moments K≤19/81 by disjoint harmonic. Thus all doubles outside the chosen pair satisfy D≤(31/32)(S+1). Complement 0 is impossible, as the sum of the 01 and 02 forward probabilities is at most 1+F0/M<4/3. For complement 1 note W01≤(63/32)S0+31/32 and W02≥S0, giving W01≤(63/95)M+31/95. Then W01+F1<2M/3 at M≥2500, contrary to the 12 majority. Thus q_02,q_12<10.

**Correct high pair.** If q_01≥22, disjoint harmonic gives K≤43/441 for the two other pair types and F2<11/5. Each D outside pair 01 obeys D≤(5/8)(S+1). Combine this with S0+D02+F2≤M/3 and 2S1+D12≤F1≤M/3:
```
D02 ≤ (5/13)(M/3 + 1 − F2),
D12 ≤ (5/21)(M/3 + 2).
```
Hence P≤(170/819)M+5/13+10/21+(8/13)(11/5)−2<5M/24 for M≥2500, by comparing slopes and the boundary.

**All remaining pair moments.** Now q_01<22 and q_02,q_12<10. The row bound F_i≤q_i²+4q_i follows from min(D_ij,D_ik)≤S_i, max(D_ij,D_ik)≤Q_i−S_i, and S_i≤2q_i−1. If q2 were maximal, q0,q1<20 by their shared pair harmonics, so F0,F1≤480. Together with F2≤M/3 this would force M≤1440. Thus q2<20 by comparing it with a larger star, and F2≤480. Now F0≥2M/3−480>32²+4·32, so q0>32. Pair harmonic then gives q2<15 and F2≤285, then q0>35. The same inequalities give q2<14 and q1<60, since 1/35+1/14=1/10 and 1/35+1/60<1/22. In particular b=F2≤252. Pair type 12 is disjoint from star 0, so K12≤69/1156 and D12≤2q1√K12<30.

Set S=S0, y=D02, x=D01 and c=F1. The total M=2S+x+y+b+c, S+y+b≤M/3 and c≤M/3 give x≥b+y. Therefore y(y+b)≤S²≤(M/3−y−b)^2. Cancelling the square of y+b gives (y+b)(2M/3−b)≤M²/9. Consequently
```
P/M ≤ 1/[9(2/3−252/M)] + 28/M
    ≤ 412906/1989375 < 5/24.
```
The middle fraction is the exact boundary at M=2500, and the upper bound decreases thereafter.

## 2. Private cohorts with arbitrary common gates

Suppose the lower outsiders distinguishing the triple consist of private cohorts D_i: a member of D_i is below i and incomparable with the other two labels. Internal cohort relations are arbitrary; transitivity prevents cross-cohort comparabilities. Each other element is uniform in its relation to the triple and separately uniform in its relation to all private cohort members. Such elements may have arbitrary relations among themselves, and can include common lower/upper outsiders and a common cap for the private components. This assumption is stronger than being unilateral.

Condition on all outside coordinates in the uniform order polytope. Translate the common private floor to zero. The top coordinate x_i is confined to [A,U], and its private component lies in [0,min(x_i,B)] for a common cap B. When there is any private member, the common private floor implies a lower bound on all designated labels, by transitivity and uniformity, so A≥0. Degenerate slices may be ignored. The private components are independent in this conditioning. For r_i=|D_i|+1 the top density is proportional to min(x_i,B)^(r_i−1). Sorted private coordinates have the same distribution as sorted independent uniforms in their allowed range, since the equally sized order chambers inside that cube merely relabel its sorted values.

For r_i≤r_j, the conditional probability that x_i<x_j lies in [1/2,r_j/(r_i+r_j)]. When both tops are below B (cap B at U if needed), their negative log ratios relative to B are independent exponentials of rates r_i,r_j, truncated at the same cutoff t. The lower comparison bound follows from stochastic order. For the upper, direct integration shows that the truncated probability that the smaller-rate exponential comes first minus r_i/(r_i+r_j) has the sign of r_i(e^(r_j t)−1)−r_j(e^(r_i t)−1), which is nonnegative. Above B the tops are uniform. In the cross-cap event the odds for i below and j above versus the reverse are (r_j/r_i)[1−(A/B)^r_i]/[1−(A/B)^r_j], lying between 1 and r_j/r_i by the integral formula for (1−e^(−rt))/r. This proves the comparison interval on every slice, hence unconditionally. The canonical ≥2/3 majorities force r1≥2r0 and r2≥2r1.

A pin via cohort i≠2 forces x2<B and x_i>x2. When x_i<B, its top and its private maximum in negative log coordinates are the smallest and second smallest of r_i independent exponentials before truncation on the minimum. Their gap is independent Exp(r_i−1). Given top i's log y and top 2's log >y, the latter's increment is a truncated Exp(r2), so the pin probability is at most (r_i−1)/(r_i+r2−1) times the comparison probability. When x_i is above B but x2 below it, the private log-maximum is independent Exp(r_i−1) on the full cap, giving the same bound against the truncated log of x2. Empty cohorts contribute zero. Therefore p≤(1/3)(1/5+1/3)=8/45. This argument does not assert that the pin probability itself decreases when imposing a common floor.

## 3. A further no-neutral moment inequality

If the unilateral triple has no neutral outsiders, fix an allowed family I of lower omission types. Let T be the length of an all-I terminal run in a uniform linear extension of the lower outsiders. Adding a dummy element above every disallowed lower outsider makes the number of extensions with the dummy at position |D|+1−t count the original words with T≥t. Thus H(t)=Pr(T≥t) is log-concave by [Stanley's rank theorem, as recapped by Shenfeld and van Handel](https://intlpress.com/site/pub/files/_fulltext/journals/acta/2023/0231/0001/ACTA-2023-0231-0001-a003.pdf), and H(0)=1 gives H(a+b)≤H(a)H(b). Summing yields E[C(T,2)]≤(ET)^2. In the no-neutral marked template the baseline gap has one spacing and the extra gap has T spacings, so the exact simplex moments give L_I/C=ET and A_I/C=E[T(T+1)/2]. It follows that Q_I C≤S_I² for Q_I=C+L_I+A_I and S_I=C+L_I, stronger than the general (S_I+C)² envelope. This inequality alone does not settle the intermediate regime.

## Verification

The exact Python replay checks rational boundaries, 2,940 labeled ideal-DP cohort fixtures, and 500 suffix examples. The [Lean companion](balance-mixed-high-M-algebra.lean) verifies supporting row inequalities and rational margins, not the conditional probability and full marked geometry. No priority claim.
