# Beyond the half-K cutoff: fixed ports and dense light-side completion

**Written theorem, not Lean-verified.** Put K=k−1≥1000.
The exact strong-clique maximum in a finite C_(2k)-free host
is (2k−1)(Δ−k+1) whenever
```
                 Δ ≥ 7K−floor(51K/100)+1.
```
This is a sufficient cutoff of 6.49K+O(1) without a matching
or missing-degree premise. For smaller K the
[unrestricted half-K bound](UNRESTRICTED-HALF-K-CUTOFF.md)
is available for K≥200. Neither result resolves the conjecture
at every degree. There is no new Lean or independent review.

Use the earlier maximum selected matching decomposition:
n=2K+1, q heavy roots, l=n−q, heavy mates Y, and free
vertices Z. Let B be the graph of missing root pairs, b=e(B).
Each missing root pair can be expanded through one of at
least k free common neighbors. For q>k, B is P_(l+2)-free
and 2b≤ql. We use the [coupled ledger](DensitySensitiveUpper.lean):
if the avoidance count saves S over the naive all-rich
light budget l(2n−1+(l−2)), it suffices that
```
                     b+choose(l,2) ≤ l(Δ−6K)+S.
```
Without extra graph information, the older pair-packing
bound saves at least choose(l,2)−1 if q≥2, or
choose(l,2)−6 otherwise. Set g=floor(51K/100), so at the
claimed cutoff Δ−6K≥K−g+1≥49K/100+1.

## 1. Treat light ports as fixed edges of a path forest

In the middle window q>k, let t be the maximum number
of missing edges in a linear forest on the q roots.
When t≤l but t is close to l, the previous port argument
can waste most of a light vertex's contacts by excluding
every interior root of the initial forest. Instead allow
the missing forest to rearrange after every port is fixed.

Put r=l+1−t≥1 and suppose r distinct light matching pairs
have an endpoint with at least 2r ambient heavy-mate
contacts. Take one such port per pair and allocate two
distinct heavy-root contacts per port, greedily and
globally without reuse. Regard their four-edge physical
paths root–mate–port–mate–root as fixed abstract edges
on the roots. These edges form a matching on the roots.

For a prefix of i chosen fixed edges, let t_i be the
maximum number of remaining missing edges in any linear
forest containing all these fixed edges. Neither type of
edge is counted twice. We have t_0=t and
```
                    t_(i−1)−2 ≤ t_i ≤ t_(i−1).
```
To insert a new fixed edge uv, no earlier fixed edge
is incident with u or v. If u and v are in different
components, delete one incident missing edge at each
endpoint of degree two to expose it. If they are in
the same path, cut an edge at u toward v and one at v
toward u (only one if those are the same edge). Then
u and v are exposed in different components. In either
case the new fixed edge can be added while losing at
most two missing edges and retaining every old fixed edge.

The bonus t_i+3i therefore rises by between one and
three at each step. At the first prefix where it
reaches l+1 (by i≤r), its excess j is at most two.
In the maximizing fixed-edge forest, endpoints of
distinct components are ordinarily adjacent: a missing
edge between them would increase t_i while preserving
the fixed edges. The [one-unit edit](UNRESTRICTED-HALF-K-CUTOFF.md)
can remove the excess if q−t≥2r+6. Indeed there are
q−t_i−i≥r+6 components. At most i components contain
a fixed edge, hence at most i nontrivial components
lack an end whose first edge is missing. If there
are j eligible sources, use j disjoint pairs of
source and spare components as in the old edit.
Orient each source so that its first edge really is
missing, ensuring the edit never removes a fixed edge.
If there are fewer than j eligible sources, at least
(q−t_i−i)−i−(j−1)≥j singleton components remain and can
instead be omitted. The resulting cycle has weight
q+l+1, the fixed ports expand separately, and the
at most t_i≤l≤k missing steps use distinct free
connectors. It is a forbidden simple cycle.

Thus in this range fewer than r light pairs can have a
2r-contact endpoint, giving at least
`(l−r+1)(q−2r+1)` savings by the old paired augmentation
bound with nonrich mate cap 2r−1.

## 2. The range l≤41K/50

Zero/one deficit uses the earlier stronger bounds.
When q≥2l+18, the previous component-port proof gives
t≤l and saves at least u(q−u−2) with u=(2l+t)/3.
The minimum over t is at an endpoint and is at least
`l min{16K/27−2/3, 2K/3−1}`, since l≤2K/3.
This exceeds lg. Together with b+choose(l,2)≤lK,
the required ledger follows.

For the rest of this range, l≥40, q>k, and
q≥59l/41+1. First t≤l still follows by weight
trimming. If l+1≤t≤l+6, the old one-unit edits have
enough components (q−l−6≥2·5+1), and t≤k.
For t≥l+7, delete any removable even ear from the
forest, losing at most six edges, then use the old
interpolation. Its low-order expectation is below
l+3 when 2q>3l+6 as before. If 2q≤3l+6, the
[exact path Turán bound](https://doi.org/10.11650/TJM/8101)
instead gives
```
  2b ≤ l(l+1)+(l/2+2)(l/2+1) < (q−3)(l+2).
```
The quotient remainder is q−l−1≤l/2+2<l+1.
For the strict comparison use q−3≥59l/41−2 and l≥40.
Thus the same low expectation holds. If no even
ear exists, global parity and the unrestricted low
expectation use only q−1>l. This completes the
proof of t≤l here.

* If 10t≥9l, apply fixed ports from §1. Then r≤l/10+1
  and q−t≥(18/41)l+1≥2r+6. The saving is at least
  (9/10)l(q−l/5−1)>l². In this portion q<2l+18 implies
  K<(3l+17)/2, so this saving exceeds lg for l≥40.
  Again b+choose(l,2)≤lK pays.
* If 10t≤9l, use the old u(q−u−2) saving (after port
  allocation q−t−2m≥q−l−2 gives enough unported
  components for the at most two edits).
  [Ning–Wang](https://arxiv.org/abs/1812.01047) gives
  b≤max{choose(t+1,2), tq/2−t²/8−t/4+1}.
  Subtract each candidate bound for b from
  l[(49/100)(q+l−1)/2+1]+u(q−u−2)−choose(l,2).
  Both differences increase in q (the slopes are
  49l/200+u and 49l/200+u−t/2).
  At q=59l/41+1 the first difference is concave
  in t, with both endpoint values positive at
  t=0 and t=9l/10 (quadratic coefficients >.61
  and >.14, linear coefficients 5/6 and 1/12).
  The second decreases in t as in the half-K proof,
  and at t=9l/10 its quadratic coefficient exceeds
  1/200 and its linear coefficient is 37/120,
  with constant −1. Thus the ledger holds.

## 3. The dense light-side range 97K/100≤l≤103K/100

Write a for the number of large light pairs, meaning that
one endpoint has at least two selected free neighbors.
Designate the other endpoint as that pair's back. These
a backs are independent in the selected edges by matching
augmentation. Every selected light endpoint not a back
will be called a front; pad missing light pairs with
isolated dummy fronts so there are 2l positions in total.

Let U=l−a. Define D_J to be the number of missing selected
edges among the 2l positions **excluding** the forced
back–back holes. Define D_M as the shortfall of actual
selected free/mate contacts from
a(n−2+q)+U·2q. Both quantities are nonnegative:
large slots cost at most n−2+q and small slots at most
2q since q≥2, as in the [old light budget](DensitySensitiveLightBudget.lean).
Absent slots cost zero. The exact saving from the naive
budget is at least
```
      choose(l,2) + U(U−3)/2 + D_J + D_M .
```
It suffices to exceed choose(l,2)+Kl/100−1.
If U≥K/6, its own term satisfies this
(K²/72−K/4≥Kl/100 for K≥1000).
If D_J+D_M≥Kl/100, use U(U−3)/2≥−1.

Suppose neither occurs. Call a position good if it misses
at most D=K/5 selected neighbors after ignoring back–back
holes. The missing-degree sum including dummies is 2D_J,
so at most l/10 positions are bad. A dummy front is never
good. The number F of good fronts is at least .867K,
and the total L of good positions is at least 1.837K,
using l≥.97K. Good fronts miss at most D vertices among
all good positions; good backs miss at most D good fronts.

There are at least lq−D_M selected mate contacts, and they
all go to fronts. For a large pair the front has at least
two free neighbors and the back has no mate contacts by
matching augmentation; its outside incidence is at most
n−2. Small slots have outside incidence at most two and
2q−2≥q, giving the total lower bound. Removing bad
fronts loses at most lq/10 contacts. Since
.97K≤l,q and q≤1.03K+1, the remaining contact graph
has more than .8K² edges. Any maximal matching between
the good fronts and heavy mates has at least this count
divided by 2l+q≤3.031K: its endpoints cover the edges.
This supplies at least 2r matching edges for
r=ceil(K/10).

Group 2r of these contacts into r disjoint pairs. Each
pair yields a front-to-front path through its two heavy
mates and roots, with four or five internal vertices:
join its roots directly if adjacent, otherwise use a
distinct free common neighbor. The internal vertices in
all paths are disjoint, and outside the light positions.
Add every other good front as a singleton block. There are
F−r blocks, each with a good front as entry and exit.
Let c be the total number of internal vertices on the
long paths, so 4r≤c≤5r. We can choose exactly
s=2k−F−c good backs to go between blocks. Indeed F+c<2k
(using F≤1.03K+K/6 and r≤.101K), and
```
 F+c+min(L−F,F−r) ≥ min(L+4r,2F+3r) ≥ 2k.
```

Match the s chosen backs to distinct block exits adjacent
to them. Hall holds: every back misses at most D exits,
and a set of more than (F−r)−D backs is larger than D,
so every exit meets that set. Now direct each block
to another block if its exit is joined to the destination
entry, using its assigned back as an intermediate vertex
if it has one. Each missing outdegree or indegree is
at most D: at the exit side the joining source is either
the assigned back or the original exit; these sources are
all distinct, and every destination is a good front.
As F−r≥.766K≥2D+2, [Woodall's theorem](https://doi.org/10.1112/plms/s3-24.4.739)
gives a directed Hamilton cycle. Its physical length
is F+c+s=2k. All actual edges used are in the host.
The contradiction proves the extra light-side saving.

If q>k then l<K in this near-tail range, and the earlier
exact-path estimate gives b+1≤l(K/2+1) since l≥.8K.
If q≤k then l≥K and b≤choose(K+1,2), giving the same
inequality. The extra saving therefore pays the new
cutoff l(49K/100+1).

## 4. Fill the two remaining windows

When 41K/50<l<97K/100 the exact path bound applies,
with q=l+1+2(K−l) and remainder less than l+1.
Writing x=l/K,
```
      b/l ≤ K[x/2+2(1−x)²/x]+1/2 .
```
The bracket is convex, so its maximum on [.82,.97]
is at an endpoint, and both values are below .49.
Thus b+1≤l(.49K+1) without the extra light-side saving.

When l>103K/100, q≤.97K+1 and
b≤q(q−1)/2≤(.97K+1)(.97K)/2. This pays the
density-only ledger even with additive 6, since
l(.49K+1)−b>6 for K≥1000.
All cases are now covered. The attaining hairy clique
is unchanged.

The replay checks 3,819,677 moderate-forest boundary
tuples, 2,888,059 fixed-port tuples, 897,305 path-tail
tuples and 358,965 light-completion resource tuples.
These finite controls are not Lean verification and do
not replace the inequalities above.
```js
let tests=0,fixed=0,tail=0,light=0;const C=n=>n*(n-1)/2;
const die=m=>{throw Error(m)};
for(let K=1000;K<=3600;K++)for(let l=2;l<=2*K+1;l++){
 const q=2*K+1-l,g=Math.floor(51*K/100),cost=l*(K-g+1);
 if(q>=2*l+18){const s=Math.min((2*l/3)*(q-2*l/3-2),l*(q-l-2));if(s+cost<l*K)die("small");continue;}
 if(50*l<=41*K){
  const path=Math.floor(q/(l+1))*C(l+1)+C(q%(l+1));
  if(2*q<=3*l+6&&2*path>=(q-3)*(l+2))die("expectation");
  for(const t of [0,1,Math.floor(l/2),Math.floor(9*l/10),Math.ceil(9*l/10),l-1,l]){
   const u=(2*l+t)/3;
   if(10*t<=9*l){
    const a=Math.floor(t/2),b=Math.max(C(t+1),C(q)-C(q-a)+t%2);
    if(b+C(l)>cost+u*(q-u-2))die("moderate");tests++;
   }
   if(10*t>=9*l){
    const r=l+1-t;
    if(q-t<2*r+6||(l-r+1)*(q-2*r+1)+cost<l*K)die("fixed");fixed++;
   }
  }
 }else if(100*l<97*K){
  const h=K-l;if(C(l+1)+C(2*h)+1>cost)die("tail");tail++;
 }else if(100*l<=103*K){
  const r=Math.ceil(K/10),D=K/5,F=l-l/10,L=2*l-l/10,qlo=.97*K;
  if(2*r*(2*l+q)>(l*qlo-l*K/100-l*q/10))die("mates");
  if(F-r<2*D+2||Math.min(L+4*r,2*F+3*r)<2*K+2)die("light cycle");
  if(l+K/6+5*r>2*K+2||K*K/72-K/4<K*l/100)die("light resources");
  light++;
 }else if(C(q)+(q<2?6:1)>cost)die("far");
}
console.log({tests,fixed,tail,light});
```
