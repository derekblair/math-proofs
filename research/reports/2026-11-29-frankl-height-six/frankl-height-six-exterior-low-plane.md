# A rank-two line must leave more than 16.7% outside

Let G be an intersection-closed family on n points, containing ∅ but not U, of inclusion rank at most five, in which every point occurs in at least half the members. Let H be a rank-two closed set of size at least three whose constituent singleton sets are closed. For n≥64,000,000, more than 167n/1000 points lie outside H. This includes the minimum-counterexample setting and requires no singleton hypothesis outside H. It improves the existing 5n/32 bound and the approximately 15.693% asymptotic threshold of the preceding method.

## Setup

Suppose instead d=n−|H|≤167n/1000. Put k=|H|, |G|=2t, A={X in G:H⊆X}, h=|A|, and R=G∖A. Use the block argument and notation from the [previous five-block argument](frankl-height-six-exterior-five-block.md). Each R-member meets H in at most one point, so h≥(1−1/(k−1))t and |R|≤(1001/1000)t. The prior uniform trace proof yields t≤(401/100)(B(d−1)+n) with B(m)=1+m+binom(m,2), since k≥2,000. For any exterior y, counting pairs (x,y) with x∈H gives

    |{X∈A:y∈X}| ≥ k−|R|/k > 765n/1000.

For the numerical bound use B(d−1)≤d²/2+1, k≥833n/1000, and check at n=64,000,000. The normalized error decreases with n. Every closure of H+y therefore has rank three, since a rank-four-or-higher closure has at most d+1 containers. The differences from H partition the exterior into b≤d blocks. A projects to a rank-at-most-three family containing each singleton block. Its minimum block frequency s>765n/1000 exceeds 2b. The [earlier moment bound](frankl-height-six-block-frequency.md) h≥s^(4/3)/2 and t≥h/2 give t>(17/100)n^(4/3)≥68n>405b. There are b≥16 blocks, since a singleton block has at most B(b−1) containers. Inclusion-exclusion on 16 blocks gives h≤16t/15+8b, and the pair cap of b now implies at most four blocks have frequency at least 2t/9. Call their count r and put l=b−r.

Let Q be the ambient closure of the union of the l low blocks. A set of one to four low points has at least (1/9−3/(k−1))t>n common containers in R: the number of R-members missing one is at most t−h+2t/9. Hence each such point set has closure of rank at most three. Greedy rank growth then shows Q has rank at most three. The same greedy process chooses at most three low points generating Q, and Q is contained in an R-member, so Q itself is in R. These generating points imply

    |R_Q| ≥ |R|−3(t−h+2t/9)=2h−5t/3 > (333/1000)t,

where R_Q consists of R-members containing Q.

## Many zero-high traces force quadratic size

Each low block J belongs to at most rb A-members selecting any high block. Hence J lies in at least s−4b>2 zero-high A-members. Their traces on Q identify them. Put L=cl(J∪(H∩Q)). If rank(Q)≤2, every such trace is L or Q. The same is true if rank(L)≥2 because rank(Q)≤3. Consequently rank(Q)=3, and for every J, rank(L)=1. If H∩Q contained a point x, the closed singleton {x} would be properly below L, an impossibility. Thus H∩Q is empty. Now L=J since L is contained both in Q and in the closed set H∪J. So each low block is an ambient rank-one closed set. Its size can exceed one.

Form the family of proper rank-two Q-traces from zero-high A-members and project to the l low blocks. The projected line family has m distinct lines, each covering at least two low blocks. Any two low blocks occur together in at most one line, since they are distinct rank-one closed sets. For each low block there are at most two other zero-high traces containing it, the rank-one trace J and the full Q trace. Thus at least q=96n/1000 lines pass through each low block, by s−4b−2>q. Since lines through a block have disjoint remainder, q≤l−1. If W is the sum of line sizes, then W≥lq, and the ordered pair count gives sum of squared sizes at most W+l(l−1). Cauchy–Schwarz gives

    m ≥ W²/(W+l(l−1)) ≥ lq²/(q+l−1) ≥ q²/2.

Since h≥m and h≤16t/15+8b, we get t>(43/10000)n² at the stated threshold, hence |R_Q|>(142/100000)n².

## The capacity above Q forces a loss of blocks

Put e=|ground∖(H∪Q)|, so e≤d−l. The intersection-closed family R_Q has Q as its minimum and relative rank at most two, as rank(Q)=3 and ambient rank is at most five. Any member is generated over Q by at most two of its points outside Q: if the current closure is smaller than the member, choose another point of that member. Each such step raises relative rank. Two H points cannot belong to the same R-member, so counting available generators gives

    |R_Q| ≤ 1+k+e+ke+binom(e,2)
          = k(e+1)+e(e+1)/2+1
          ≤ n(e+1)+1.

Thus e>(141/100000)n. Also, using |R|≤(1001/1000)t and |R_Q|>(333/1000)t gives

    |R|/k < (1001/333)[(1+e/(2k))(e+1)+1/k] < (331/100)(e+1),

where e≤167n/1000 and k≥833n/1000.

For a fixed low block, zero-high proper rank-two traces through it number at most l−1, and the two endpoints give at most l+1. Including positive-high members yields s≤rb+l+1≤5l+17≤5(d−e)+17. Combined with s≥k−|R|/k, this gives

    n−6d = k−5d < 2031/100−(169/100)e < −(2/1000)n.

This contradicts d≤167n/1000. The feedback is that the high-block fibers leave enough degree on zero-high traces to force quadratically many members. The low-point closure can support that many common containers only if line-exterior points are spent outside Q, which lowers the upper frequency cap.

## Verification

The companion JavaScript replay tests exact-integer arithmetic and randomized local combinatorics. It passed on 1,905 closed families, including 1,900 with Q of rank three, 1,585 accepted rank-one-low-block cases with a nonsingleton low block, and 747 rank-three cases with high points in Q. The fixture statistics are checks of the local counting steps, not candidate counterexamples. This is an independently checked written proof with supporting replay. Lean proves the six scalar margins, not the combinatorial argument or the conjecture. The full height-six conjecture remains open.

## Corollary: two lines cannot cover 85.8%

Suppose two distinct rank-two lines with closed constituent singletons have union at least 0.858n. The new single-line bound puts each size above (0.858−0.833)n=n/40. They meet in at most one point, so exclusive side sizes and both kᵢ−1 are at least n/41. Set d=n−|H₁∪H₂|≤0.142n. Use the [previous two-case proof](frankl-height-six-two-line-close.md) with the following stronger constants.

- **No common rank-three plane.** Its bound on the joint class is J≤d+1 and its uniform size bound t≤2.5n². The neither-line class R has size at most J+2t/(n/41)<500n. An exclusive cross pair needs at least 0.716n−2 members after subtracting the joint class. If the lines meet, these demands all fall on R and are disjoint, forcing more than 500n. Otherwise, the product of the two unsupported label counts is below 1,000. One side is thus supported except for at most 32 labels and in particular at least half its points. The reverse-support and averaging bounds are each at most 2|R|/(n/40)≤40,000. So for every y on the forward-supported side, the H₁-only frequency is at least 0.716n−40,002>0.715n. This exceeds d+1. It forces distinct rank-three closures with H₁ and yields t>405n by the disjoint fibers (each H₁-only member meets H₂ in at most one point). The previous low-block argument now applies verbatim and upper-bounds one such frequency by 5d+6≤0.71n+6, a contradiction.
- **Common rank-three plane.** Keep s=|U−P|≤0.142n and v the smaller exclusive side size. The same count gives (1−82/n)|R|≤B(s), hence |R|<0.01009n² and M=|R|/v<0.414n. Each point outside P now has frequency above (0.858−0.142−0.414)n=0.302n in each pure line class, exceeding 2s. The cubic bound gives aᵢ>n^(4/3)/12, hence Δ=t−|R|>32n. The same top-block argument works because 8M+21s<32n. Both top frequencies exceed n and their product cannot inject into R of size below n².

Thus |H₁∪H₂|<429n/500. This does not change the singleton assumptions or settle the unbounded-height problem. No priority claim.
