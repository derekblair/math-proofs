# Grouped ordinary KL checker: smaller scalar certificate

Supplement to [the assembled written proof](FULL-ORDINARY.md). The compressed certificates replay both medium-probability bands in exact arithmetic. Neither simplification nor the resulting checker is yet verified in Lean. No claim of priority.

## Two comparable corners suffice

For fixed count j and 0<p<1, n>j, write
F(n,p)=j log(j/(np))+(n−j) log((1−j/n)/(1−p)), with the first term zero at j=0.
The signs of both partial derivatives are the sign of np−j:
∂n F=log((1−j/n)/(1−p)) and ∂p F=(np−j)/(p(1−p)).
In a positive rectangle [l,u]×[v,w], a point with np≥j can move up in both coordinates without leaving that region, hence F(n,p)≤F(u,w). A point with np≤j can move down in both coordinates, hence F(n,p)≤F(l,v). These are the only two corners needed, and both are attained. In a wholly one-sided rectangle, the opposite corner bounds the minimum; otherwise F≥0 is sufficient. These arguments also apply when a side is degenerate or equality holds at the fitted count. For each count j on side r, substitute l=max(n_L,2j+r) before applying the result. In the grouped sector l>j.

## Exact fitted weights decrease with sample size

Write W(n,j)=choose(n,j) j^j (n−j)^(n−j)/n^n, with 0^0=1. For n≥1 and 0≤j≤n,
```
W(n+1,j)/W(n,j) = A(n−j)/A(n),
A(0)=1,  A(x)=(1+1/x)^x  for x>0.
```
Cancel choose(n+1,j)/choose(n,j)=(n+1)/(n+1−j) and the remaining powers. When j=n the numerator factor is 1, not undefined. For x>0, the derivative of log A(x) is log(1+1/x)−1/(1+x)>0: integrate 1/(1+t) on [0,1/x] and bound strictly below by its right-endpoint value. Since A(x)>1 for x>0, the comparison extends to x=0. Consequently W(n,j) is decreasing in n for 0<j≤n and constant for j=0. A count-specific exact rational roof is W(max(n_L,2j+r),j). It replaces the Poisson factor and the inner square-root correction. The outer square root of the tilt remains.

## Directly reproducible pilot edits

Use the grouped functions of FULL-ORDINARY.md. First, in groupedGen keep only zA=rate(m,k,u) and zD=rate(N,k,v); take the high endpoint as zD[1] if k*Q≤m*u, otherwise zA[1] if k*Q≥N*v, otherwise max(zA[1],zD[1]). In groupedAudit keep only the corresponding two rows, with the same one-sided tests; the second row is now index 1. This leaves the existing low-bound branching and all geometric skip tests intact.

Separately, to test the exact mass roof on the same scale, replace the product of the Poisson mass bracket and the inner square-root bracket by S*fit(m,k), where fit(n,k)=ceil(S*W(n,k)). The generator uses cached factorial quotients and integer powers. The auditor may instead compute each choose row with c_0=1 and c_i=c_(i−1)*(n+1−i)/i before taking the integer ceiling by quotient and remainder. The resulting ranges and leaf acceptance use the original fourth power of S. This is a certificate simplification, not a bound on end-to-end replay runtime.

Pilot exact checks: on n=128–191 and n=896–927, the two-corner-only change replayed 1,144 original arithmetic leaves and 81 geometry markers, with identical maximum certified bounds. With the exact fitted mass change alone, both roots replay with the same counts and slightly smaller grouped numerators (6545383430514223874048 and 6544976411039404916736 over 4722366482869645213696). That run shared the fitted-weight constructor, while the ratio identity and inequalities were checked independently by binomial recurrence and cross-products for 8,608 pairs, including both endpoints through n=128 and 224 pseudorandom larger pairs up to n=4096. A second pilot with independent fitted-weight arithmetic reproduced both results. See the full replay below.

## Full independent exact replay

Both scripts apply the two-corner enclosure and exact fitted-weight roof. The generator computes choose by factorial quotients. The verifier independently computes it by reversible integer recurrences and rounds the mass via quotient and remainder. It also independently recomputes rate and tilt scalar bounds, validates every included or skipped leaf, and checks the integer rectangle coverage. Run in Node.js:

```
node replay-grouped-bhalf-to16.cjs
node replay-grouped-b16-to64.cjs
```

| Minority mean B=np | Integer n | Root groups | Arithmetic leaves | Validated skip leaves | Area in grid ticks |
| --- | --- | ---: | ---: | ---: | ---: |
| [1/2, 16] | 4–1024 | 11 | 10,656 | 310 | 29,976,690,688 |
| [16, 64] | 128–4096 | 31 | 29,754 | 1,097 | 116,530,348,032 |

For lower B the p interval is clipped outward to [1/(2n_U),16/n_L]; for upper B it is [16/n_U,64/n_L]. The remaining skip proof uses the same small-tilt condition as FULL-ORDINARY.md. Maximal verified numerators are respectively 6546047266255351578624 and 6546140165070885224448 (shared denominator 4722366482869645213696); each lies below the comparison ceiling 1.3862. A separate exact aggregation checked all 42 consecutive roots and both area totals. The two-corner-only variant also reproduced the old upper-band totals and maximum exactly.

These scripts reduce the two medium-probability bands from 122,967 arithmetic checks to 40,410, about 67%. This is not an end-to-end speed benchmark, a new analytic sector, or a Lean verification. The other sectors and the signed dependency are unchanged. The next task is to formalize the two rectangle lemmas and exact arithmetic in Lean.

## Third grouped sector: p from 1/8 to 1/2

`node replay-grouped-high-p.cjs` covers 3≤n≤512, 1/8≤p≤1/2 and np≤64, replacing the 510 per-order roots in [SMALL-MEAN-SECTORS.md](SMALL-MEAN-SECTORS.md). The same two-corner and exact-weight lemmas apply. Clip only the ceiling of p to 64/n_L. In this region the small-tilt shortcut is **not** used; only empty p rectangles are skipped.

All nine consecutive groups pass independent exact replay: 38,021 arithmetic leaves and 528 independently verified empty leaves, area 51,338,280,960 ticks, and maximal numerator 6546128711568284712960 at denominator 4722366482869645213696, less than 1.3862. The old count for this sector was 104,665. Across the three sectors the totals are now 78,431 arithmetic leaves and 1,935 geometric checks, versus 227,632 arithmetic leaves before compression. Those counts do not include the separately treated n=2 sector. The analytic proof and all three exact checkers still require Lean certification.
