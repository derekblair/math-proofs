# Ports over a maximum missing forest give a one-third-K gain

**Written theorem, not yet in Lean.** For K=k−1≥200 put
g=floor((2K−17)/6). In finite C_(2k)-free hosts, the exact
maximum strong clique size is (2k−1)(Δ−k+1) whenever
Δ≥7K−g+1. This improves the
[quarter-K result](MAXIMUM-LINEAR-FOREST-CUTOFF.md).
The half-K cutoff now works without extra assumptions
throughout q≥2l+18 (roughly l≤2K/3), where q is the
heavy-root count and l=2K+1−q. The unrestricted half-K
theorem remains open.

Use the previous setup. The missing-root graph B is
P_(l+2)-free and has 2b≤ql when q>k; each of its
steps has at least k common free neighbors for lifting.
We work first in the window 2≤l and q≥2l+18, so
q>k and l+2≤k.

## 1. Endpoints of distinct maximum-forest components are ordinarily joined

Choose a maximum-size missing linear forest F on the q roots,
including singleton components, with t edges. Any two
endpoints of distinct components are ordinarily adjacent
in the ambient graph, with a singleton counted as its
own endpoint. If they had a missing edge, adding it would
concatenate the two paths and increase t. This is stronger
than endpoint adjacency just to isolated roots. In
particular the oriented physical paths can be stitched
directly, without a singleton separator between them.

## 2. Finish the large-forest case without a large unused set

Suppose t≥l+1.

* If l+1≤t≤l+6, omit j=t−(l+1) singleton roots of F.
  They are available: a forest with t edges meets at most
  2t nonsingleton roots, so at least q−2t≥6 are singleton.
  Stitch the other components in any cyclic order.
  The resulting root cycle has q−j vertices and exactly
  t missing steps. Its weight is q−j+t=q+l+1=2k.
  Here t≤l+6≤k for K≥200 in the stated window
  (indeed 3l≤2K−17).
* If t≥l+7 and any even-parity missing-edge triple exists,
  reserve it as a removable ear. Deleting its vertices
  from F loses at most six edges, so a subforest of l+1
  missing edges remains disjoint from the ear. Use the
  [previous interpolation proof](MAXIMUM-LINEAR-FOREST-CUTOFF.md):
  the low expected count is at most 1+ql/(q−3)<l+3
  since 2q>3l+6. The high order contains the subforest.
  Adjacent transpositions reach count l+1 or count l+2;
  at l+2 delete the ear middle without changing the count.
  Lift the resulting exact cycle.
* If no even-parity triple exists on the entire core,
  the previous parity argument applies unchanged.
  Every spanning cyclic order has missing count parity
  q≡l+1 mod 2, while the expected count is below l+1.
  A high order contains l+1 missing forest edges, and
  swaps of step at most two cannot skip l+1.

Thus in a C_(2k)-free graph the maximum forest has t≤l.

## 3. Use light ports to join forest components directly

Write s for the number of nontrivial components. The number
of ineligible interior roots is t−s, and each component
has at most two eligible endpoints. Let
```
      m=ceil((l+1−t)/3),     j=t+3m−(l+1),     p=t+2m.
```
Call a light pair rich if an endpoint meets at least p+1
heavy mates in the ambient graph. If there are m rich
pairs, select distinct ports, one per pair. For each port,
choose two contacts whose roots are endpoints in two
different as-yet unused forest components.

The greedy choice is always possible. At most t−s contact
roots are interiors. Before the last port, at most 2(m−1)
components have been used by other ports. These contain
at most 2(m−1)+s eligible endpoints: one per used component,
plus at most one extra for each nontrivial component.
So at most t+2m−2 contact roots are blocked, leaving at
least three, spread over at least two different unused
components. Use the chosen port to concatenate its two
components by the path root–mate–port–mate–root. Orient the
two original paths so that the selected endpoints meet the
port. All mate and light vertices are distinct; missing
forest edges lift through distinct unmatched vertices,
so these combined physical paths are internally disjoint.

Before omitting j≤2 roots, at least q−2t−2m≥q−2l−2
singleton roots did not participate in any port. Drop
any j of them. Every combined path has anchors in its
own original forest components. Distinct paths use
disjoint such components, so their exit-to-entry joins
are all ordinary by maximality. Concatenate cyclically.
The result has q+t+3m−j=q+l+1=2k vertices, a contradiction.

Thus at most m−1 light slots are rich. As before a rich
slot costs at most n−2+q and a nonrich one at most n−2+p,
in selected outside edges plus selected mate contacts;
0≤p≤n−2 here. Padded empty slots only help. Put
u=(2l+t)/3. Since m≤(l−t)/3+1, the saving is at least
```
        (l−m+1)(q−p) ≥ u(q−u−2).
```
Both factors are nonnegative. Minimize the concave right
side at t=0 or t=l. Their comparisons against lK/2
respectively reduce to 15q≥25l+39 and 3q≥5l+7, which
follow from q≥2l+18. Thus the coupled incidence budget
with its full l-choose-2 term is paid at the half-K
degree target just as in the previous argument.

## 4. Universal cutoff

For g=floor((2K−17)/6), every 2≤l≤2g has q≥2l+18.
The stronger half-K branch applies in that window.
For l>2g and q>k, the earlier missing path bound
gives b≤l(K−g), enough for
[the density-only budget](DensitySensitiveUpper.lean)
at Δ≥7K−g+1. As before, fewer roots, zero or one deficit,
and explicit attainment use known parts of the proof.
No independent review, Lean verification or priority
claim for the new bound.

The finite replay checked 1,306,925 window tuples
(at four forest sizes each) and 1,500 actual
endpoint-contact allocations.
```js
let checks=0,pack=0,seed=41031;
const f=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
for(let K=200;K<=2000;K++){
 const g=Math.floor((2*K-17)/6);
 for(let l=2;l<=2*g;l++){
  const q=2*K+1-l;
  if(q<2*l+18||l+2>K+1)throw Error("window");
  for(const t of [0,l,Math.floor(l/2),f(l+1)]){
   const m=Math.ceil((l+1-t)/3),j=t+3*m-(l+1),p=t+2*m;
   if(q-2*t-2*m<j||t+2*m>q+l-2||(l-m+1)*(q-p)<l*Math.floor(K/2))throw Error("budget");
  }
  checks++;
 }
}
for(let r=0;r<1500;r++){
 const l=2+f(40),q=2*l+18+f(20),t=f(l+1),parts=[];let left=t,idx=0;
 while(left){const e=1+f(left);parts.push(Array.from({length:e+1},()=>idx++));left-=e;}
 while(idx<q)parts.push([idx++]);
 const owner=[];parts.forEach((p,i)=>p.forEach(v=>owner[v]=i));
 const m=Math.ceil((l+1-t)/3),p=t+2*m,used=new Set(),joins=[];
 for(let port=0;port<m;port++){
  let score=Array.from({length:q},(_,i)=>i);
  for(let i=q-1;i;i--){const j=f(i+1);[score[i],score[j]]=[score[j],score[i]];}
  score=score.slice(0,p+1).filter(v=>{const a=parts[owner[v]];return !used.has(owner[v])&&(v===a[0]||v===a.at(-1));});
  const u=score[0],v=score.find(w=>owner[w]!==owner[u]);
  if(score.length<3||v===undefined)throw Error("port");
  used.add(owner[u]);used.add(owner[v]);joins.push([u,v]);
 }
 const j=t+3*m-(l+1);
 if(parts.filter((a,i)=>a.length===1&&!used.has(i)).length<j||q+t+3*m-j!==q+l+1)throw Error("completion");
 pack++;
}
console.log({checks,pack});
```
