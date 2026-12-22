# A 6.476K sufficient cutoff

**Written sharpened assembly, not Lean-verified.** For K=k−1≥1000
the exact strong-clique maximum in finite C_(2k)-free hosts is
(2k−1)(Δ−k+1) for
```
                 Δ ≥ 7K−floor(131K/250)+1.
```
This refines the [fixed-port and dense-light proof](BEYOND-HALF-K-CUTOFF.md)
without a new matching or missing-degree premise. The new tools
are a König matching certificate for the light-side connectors
and use of the actual remainder in the exact path bound to
supply the low cycle for parity interpolation. The original
all-degree conjecture is not settled.

Use q+l=2K+1 and b=e(B) as before, with B the missing heavy-root
graph. To pay the coupled edge budget it is enough to show
`b+choose(l,2) ≤ l(119K/250+1)+S`, where S is the saving
from the all-rich light bound. Here 119/250=.476 and
131/250=.524. All decimal constants below are terminating
rational numbers. Zero and one deficit use the prior results.

## 1. The forest range l≤.86K

If q≥2l+18, use the old component-port saving with the
same lower estimate l·min(16K/27−2/3,2K/3−1), which
exceeds .524Kl. The path edge bound pays the rest.
Otherwise l>(2K−17)/3≥40, q>k, and q≥57l/43+1.

The proof that the maximum missing forest size t is at
most l uses the same one-unit edits when l+1≤t≤l+6
(the block supply q−l−6≥11 suffices, and t≤k).
For t≥l+7 freeze an even removable ear and delete its
three vertices from the forest; at least l+1 missing
forest edges remain. When 2q>3l+6 the usual expected
missing count with a fixed ear is less than l+3.
Otherwise write w=q−l−1. Then (14/43)l≤w≤l/2+2,
and the [exact path theorem](https://doi.org/10.11650/TJM/8101)
gives 2b≤l(l+1)+w(w−1). The difference between
(q−3)(l+2) and this upper bound is
```
                      w(l−w)+3w−l−4 > 0.
```
For example w(l−w)≥(14l/43)(l/2−2) and l≥40.
Thus the fixed-ear average is again less than l+3.
No even ear means global fixed parity, needing only
the ordinary expectation and q−1>l. Therefore t≤l.

For t≥3l/4, set r=l+1−t≤l/4+1. The fixed-prefix
port proof applies: q−t−2r≥(57/43+3/4−2)l−1>6
since l>(2K−17)/3. The saving is at least
`(3/4)l(q−l/2−1)`, exceeding .524Kl. To see this,
use K=(q+l−1)/2 and set q=57l/43+1, the worst
case because the saving has slope 3l/4 while
.524Kl has slope .262l. The difference there is
greater than .009l². Again b+choose(l,2)≤lK pays.

For t≤3l/4, use the old component-port saving u(q−u−2),
u=(2l+t)/3, with up to two one-unit edits after port
allocation; q−l−2≥7 suffices. The [forest Turán bound](https://arxiv.org/abs/1812.01047)
gives b≤max(choose(t+1,2),tq/2−t²/8−t/4+1).
Subtract each of these candidates from
```
 l[.476(q+l−1)/2+1]+u(q−u−2)−choose(l,2).
```
Both differences increase in q. At q=57l/43+1 the
first is concave in t, with positive endpoints t=0
and t=3l/4: its quadratic coefficients exceed .49 and
.14 respectively, with positive linear coefficients
5/6 and 5/24. The second decreases in t on this interval
(its derivative is −q/6−5/12−4l/9+t/36).
At t=3l/4 its quadratic coefficient exceeds .001
and its linear coefficient is 19/48, with constant −1.
This is positive for l≥40. The ledger follows.

## 2. Near the light/heavy balance: .93K≤l≤1.07K

Keep the split into large light-pair backs (independent),
nonback fronts and dummy fronts from the previous proof.
Use a for the number of backs, U=l−a, D_J for missing
edges outside the forced back–back holes, and D_M for
the actual free/mate contact shortfall. The saving is
at least choose(l,2)+U(U−3)/2+D_J+D_M.
We show it is at least choose(l,2)+.024Kl−1.

If U≥K/4, its own term is at least K²/32−3K/8>.024Kl.
If D_J+D_M≥.024Kl, the assertion follows because
U(U−3)/2≥−1. Otherwise let D=.24K. At most l/5
positions have missing degree exceeding D (ignore
forced back–back holes). Discard those positions,
including all dummy fronts. The remaining good
positions satisfy
```
       F ≥ .8l ≥ .744K         good fronts,
       L ≥ 1.8l ≥ 1.674K       all good positions,
       L−F ≥ .8l−U ≥ .494K    good backs.
```
Their mate contact graph has at least
`.8lq−.024Kl > .66K²` edges; this is the
old selected contact lower bound lq−D_M minus
at most lq/5 from discarded fronts. All contacts
go to fronts. Both q and l are at least .93K,
and q≤1.07K+1. Unlike the earlier maximal-matching
bound, use **König's theorem**: a maximum bipartite
matching has the size of a minimum vertex cover.
No vertex covers more than 1.32K contact edges:
the number of fronts is at most l+U≤1.32K,
and q≤1.071K. The matching size is therefore more
than K/2. Choose 2r edges from it for r=ceil(.175K).
Their distinct good front endpoints are used for r
long paired paths with four or five internal vertices,
through two heavy mates and two roots and possibly a
distinct common free neighbor.

Clip the good fronts to at most K if necessary,
retaining all 2r used endpoints. Let F' be their
new number and L' the total with the unchanged good
backs. Then F'≥.744K, L'≥1.494K, and indeed
if no clipping was needed L'≥1.674K. If c is the
number of internal vertices of the long paths,
```
       F'+c≤K+5r<2k,
       F'+c+min(L'−F',F'−r)
                ≥ min(L'+4r,2F'+3r) ≥ 2k.
```
Thus choose exactly 2k−F'−c backs, at most F'−r.
The number of front-anchored blocks is F'−r≥.568K,
greater than 2D+2 for K≥1000. The previous Hall
assignment to exits works, followed by the same
directed Woodall Hamilton cycle using good front
and back adjacencies. The physical cycle is 2k,
contradicting the hypothesis.

So the additional .024Kl−1 saving holds. At l<K
use the exact path tail to bound b+1≤l(K/2+1);
for l≥K use q≤K+1 and b≤choose(K+1,2), with
the same conclusion. This pays the claimed cutoff.

## 3. Density-only windows and attainment

For .86K<l<.93K, the bracket
x/2+2(1−x)²/x in the exact path bound is convex.
Both endpoint values are less than .476
(.475582 and .475538 are strict upper roundings).
Thus b+1≤l(.476K+1). For l>1.07K, q≤.93K+1 and
b≤choose(q,2), which easily pays even the additive
6 in the most conservative density-only budget.
All deficits are covered. The earlier hairy complete
graph attains the bound unchanged.

Finite checks sampled all the interval resources at
integer K from 1000 through 2200: 1,228,963 moderate
forest tuples, 850,836 fixed-port tuples, 134,493
intermediate path tuples, and 269,037 dense light-side
resource tuples. No independent review, Lean verification
or priority claim.
```js
let modest=0,strong=0,path=0,sides=0;const C=n=>n*(n-1)/2;
const die=m=>{throw Error(m)};
for(let K=1000;K<=2200;K++)for(let l=2;l<=2*K+1;l++){
 const q=2*K+1-l,g=Math.floor(131*K/250),cost=l*(K-g+1);
 if(q>=2*l+18){const s=Math.min((2*l/3)*(q-2*l/3-2),l*(q-l-2));if(9*(s+cost-l*K)<0)die("small");continue;}
 if(50*l<=43*K){
  const B=Math.floor(q/(l+1))*C(l+1)+C(q%(l+1));
  if(2*q<=3*l+6&&2*B>=(q-3)*(l+2))die("ear");
  for(const t of [0,Math.floor(3*l/8),Math.floor(3*l/4),Math.ceil(3*l/4),l]){
   if(4*t<=3*l){
    const a=Math.floor(t/2),b=Math.max(C(t+1),C(q)-C(q-a)+t%2),u3=2*l+t;
    if(9*(b+C(l)-cost)>u3*(3*q-u3-6))die("moderate");modest++;
   }
   if(4*t>=3*l){
    const r=l+1-t;if(q-t<2*r+6||(l-r+1)*(q-2*r+1)+cost<l*K)die("fixed");strong++;
   }
  }
 }else if(100*l<93*K){
  const w=K-l;if(C(l+1)+C(2*w)+1>cost)die("path");path++;
 }else if(100*l<=107*K){
  const r=Math.ceil(7*K/40),F0=Math.min(Math.ceil(4*l/5),K),B0=4*l/5-K/4;
  if(2*r*(l+K/4+1)>4*l*q/5-3*l*K/125)die("mate matching");
  if(25*(F0-r)<12*K+50||2*F0+3*r<2*K+2||Math.min(9*l/5,K+B0)+4*r<2*K+2)die("blocks");
  if(K+5*r>=2*K+2||K*K/32-3*K/8<3*K*l/125)die("tail resources");
  sides++;
 }else if(C(q)+(q<2?6:1)>cost)die("few roots");
}
console.log({modest,strong,path,sides});
```
