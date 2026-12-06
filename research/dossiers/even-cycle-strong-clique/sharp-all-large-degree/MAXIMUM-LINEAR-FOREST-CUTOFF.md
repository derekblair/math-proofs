# A maximum missing linear forest yields a quarter-K gain

**Written theorem, not Lean-verified.** Put K=k−1≥200 and
g=floor((2K−7)/8). The exact maximum size of a strong clique
in a finite C_(2k)-free graph of maximum degree at most Δ is
```
             (2k−1)(Δ−k+1)     for Δ ≥ 7K−g+1.
```
This substantially improves the [written denominator 31](HALL-COVER-CUTOFF.md)
and the [Lean-verified denominator 56](SharpExtremalFiftySix.lean).
The upper proof uses no extra matching or degree assumption.
It also proves the half-K cutoff throughout an uncapped
deficit window reaching roughly K/2. The full half-K cutoff
for every deficit is not proved here.

Use the prior heavy-root decomposition. Write n=2K+1,
q for the number of heavy roots, and l=n−q. The missing
ambient graph B on those q roots is P_(l+2)-free if q>k,
with 2e(B)≤ql. Each missing pair can be lifted to a two-edge
path through any of at least k common free neighbors.
As in the existing weighted-cycle proof, any simple cyclic
root order of weight 2k, with ordinary edges of weight 1
and missing edges of weight 2, can be lifted when it uses
at most k missing edges. We will only use 2≤l and q≥3l+8,
so l+2≤k and q>k.

## 1. Large missing linear forests force an exact cycle

Suppose B has a linear forest with l+1 edges. Here a linear
forest consists of vertex-disjoint ordinary paths of B;
ignore its singleton vertices. Such a forest uses at most
2l+2 roots, so its unused root set R has size at least
q−2l−2. Any cycle listing all q roots and listing each
forest path contiguously has at least l+1 missing edges.
The difficulty is realizing **exactly** the desired weight.

Call three consecutive distinct roots a,b,c a removable
ear if the missing-edge indicators obey
```
          B(a,b)+B(b,c)=B(a,c).
```
An unordered triple can be ordered as such an ear exactly
when its number of missing edges is even: zero works
in any order, and with two missing edges choose one
missing edge as the shortcut and the other as an incident
edge. Removing b from an order containing this ear reduces
its root count by one without changing its missing count.

If R contains an even triple, use it as the ear outside
the original forest. If R contains no even triple but
the full root set does, choose any even triple in the full
set as the ear. On R the ordinary complement has even
parity on every triangle, hence is a complete bipartite
cut: for a fixed base root v, adjacency between other
roots x,y is the xor of their adjacencies to v. Thus B[R]
is a union of two cliques, either possibly empty. Delete
the at most three ear vertices from R. In the resulting
two cliques, disjoint spanning paths have at least
|R|−5≥l+1 missing edges, from q≥3l+8. Trim paths to exactly
l+1 edges. We have again found the requisite forest disjoint
from the chosen ear.

Keep the ear fixed as the first three roots. A high order
places the l+1 forest edges contiguously and has missing
count at least l+1. A low order exists with count at most
l+2: in a uniformly random order of all the remaining
roots, the fixed ear costs at most one missing edge and
each other possible missing edge occurs with probability
at most 2/(q−3). This follows by contracting the ear to a
single block: a pair of other roots has this adjacency
probability, and the joins to its entry and exit have
only 1/(q−3) probability each. Thus the expected missing
count is at most 1+ql/(q−3)<l+3. If the low order already
has l+1 missing edges, its weight is 2k. If it has l+2,
remove the middle of the ear and its weight is 2k.
Otherwise swap consecutive roots of the tail to turn the
low order into the high order. Each swap changes at most
two undirected edges on either side of the swapped pair,
so the first count exceeding l is either l+1 or l+2.
Use it or remove the ear, respectively. All resulting
orders have at least three vertices and at most k
missing steps, so the ambient lift works.

In the remaining case the entire root set has no even
triple. Now B itself is a union of two cliques. A spanning
cyclic order has missing count congruent to q modulo 2,
because the number of steps crossing a cut is even.
This is the same parity as l+1 since q+l=2K+1.
A uniform random cyclic order has expected missing count
2e(B)/(q−1)≤ql/(q−1)<l+1, so a low order exists. A high
one comes from the forest. Consecutive transpositions
interpolate in jumps of at most two with fixed parity,
so a count of l+1 occurs. This also yields the forbidden
cycle.

We conclude that the maximum number t of edges of a
linear forest in B is at most l, throughout q≥3l+8.

## 2. A maximum forest supplies both its own cover and its anchors

Take a maximum missing linear forest with t≤l edges,
s≤t nontrivial paths, and t+s roots on those paths.
Its remaining root set L is an ordinary clique:
a missing edge between two unused roots would extend
the forest. **Every endpoint of a nontrivial forest path
is ordinarily adjacent to all of L**, because a missing
edge from an endpoint to an unused root would extend it.
In particular we need neither a small missing-degree
hypothesis nor a Hall allocation for the path anchors.

Set m=ceil((l+1−t)/3), j=t+3m−(l+1)∈{0,1,2}, and
p=t+s+2m−1. Call a light pair rich if either endpoint
has at least p+1 ambient contacts to heavy mates. If there
are m rich pairs, choose a port in each and attach it to
two mates whose roots lie in L. Each port has at least
2m usable roots in L, so globally distinct roots can
be chosen greedily. These port paths each have five
physical vertices, and their two anchors are in L.
Lift all t missing forest edges through distinct common
free neighbors. The forest paths and port paths are
disjoint since they respectively use forest roots with
free vertices and roots in L with heavy mates and light
ports. Include all remaining roots of L except any j as
singletons; q≥3l+8 provides enough unused roots. In fact
the number of L-anchored blocks is
```
          q−t−s−m−j ≥ s,
```
since t+2s+m+j≤3t+(l−t)/3+3≤3l+3.
Place one L-anchored block between each pair of forest
paths (cyclically) and use the remaining blocks anywhere
among L-anchors. All needed ambient joins exist by the
clique and endpoint properties; the case s=0 uses only
L-anchored blocks. The resulting cycle length is
q−j+t+3m=q+l+1=2k. Thus fewer than m light pairs are rich.

The [prior paired contact count](GainHundredNonrichPair.lean)
gives cost at most n−2+q for a rich light pair and at
most n−2+p for a nonrich one, because 0≤p≤n−2 here.
Empty padded slots only help. The saving from the all-rich
budget is at least (l−m+1)(q−p). Using s≤t and
m≤(l−t)/3+1 gives
```
 (l−m+1)(q−p) ≥ [(2l+t)/3] [q−(4t+2l)/3−1].
```
Both factors are nonnegative in the window. The right
side is a concave quadratic in t∈[0,l], so it is at least
the smaller endpoint value. At t=0 it is
(2l/3)(q−2l/3−1); at t=l it is l(q−2l−1).
Both are at least l(q+l−1)/4=lK/2 for q≥3l+8:
after clearing denominators the two tests are
15q≥25l+15 and 3q≥9l+3, respectively.
Thus the saving pays l floor(K/2).

## 3. Combine the windows

The coupled root-incidence count with this saving
requires only b+choose(l,2)≤l(Δ−6K+floor(K/2)), where
b=e(B); this is the [same binomial identity](DensitySensitiveUpper.lean)
and contact budget as in the previous capped proof.
By 2b≤ql the left is at most lK. The half-K cutoff
Δ≥7K−floor(K/2)+1 therefore suffices in the entire
window 2≤l, q≥3l+8.

For the claimed universal result take g=floor((2K−7)/8).
At l≤2g the window condition follows from 4l≤2K−7.
At l>2g and q>k we have q≤2(K−g), so the old path
bound gives b≤l(K−g) and b+1≤l(K−g+1). The density
budget supplies the result at Δ≥7K−g+1. All-heavy,
single-deficit and few-root cases follow from the earlier
results. The attaining hairy complete graph is unchanged.

Exact controls checked 3,976,797 arithmetic window tuples
(four forest lengths per tuple) and 1,000 actual missing
graphs with large forests and an interpolated root cycle.
These are not Lean verification, independent review,
or evidence of priority. No external linear-forest extremal
theorem is invoked; only the earlier missing-path and
free-neighbor lemmas are needed.
```js
let geom=0,high=0,low=0,seed=41017;
const f=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
for(let K=200;K<=4000;K++){
 const g=Math.floor((2*K-7)/8);
 for(let l=2;l<=2*g;l++){
  const q=2*K+1-l;if(q<3*l+8||l+2>K+1)throw Error("window");
  for(const t of [0,l,Math.floor(l/2),f(l+1)]){
   const s=t,m=Math.ceil((l+1-t)/3),j=t+3*m-(l+1),p=t+s+2*m-1;
   if(q-t-s-m-j<s||p>q+l-2||(l-m+1)*(q-p)<l*Math.floor(K/2))throw Error("forest ledger");
  }
  geom++;
 }
}
for(let it=0;it<1000;it++){
 const l=2+f(9), q=3*l+8+f(10), sizes=[];
 for(let n=q;n>0;){const s=Math.min(n,1+f(l+1));sizes.push(s);n-=s;}
 const id=sizes.flatMap((s,i)=>Array(s).fill(i)),B=(a,b)=>id[a]===id[b],vs=id.map((_,i)=>i);
 let forest=[],remaining=l+1;
 for(let i=0;i<sizes.length&&remaining;i++){
   const group=vs.filter(x=>id[x]===i),used=Math.min(remaining,group.length-1);
   if(used){forest.push(group.slice(0,used+1));remaining-=used;}
 }
 if(remaining){low++;continue;}
 const trip=(V)=>{for(let i=0;i<V.length;i++)for(let j=0;j<V.length;j++)for(let k=0;k<V.length;k++)
  if(i!==j&&j!==k&&i!==k&&Number(B(V[i],V[j]))+Number(B(V[j],V[k]))===Number(B(V[i],V[k])))return [V[i],V[j],V[k]];};
 const used=new Set(forest.flat()),R=vs.filter(x=>!used.has(x));let ear=trip(R);
 if(!ear){
   ear=trip(vs);
   if(ear){
     forest=[];remaining=l+1;
     for(let i=0;i<sizes.length&&remaining;i++){
       const group=R.filter(x=>id[x]===i&&!ear.includes(x)),n=Math.max(0,Math.min(remaining,group.length-1));
       if(n){forest.push(group.slice(0,n+1));remaining-=n;}
     }
     if(remaining)throw Error("refill");
   }
 }
 const fixed=ear??[], frozen=new Set([...fixed,...forest.flat()]);
 const H=[...fixed,...forest.flat(),...vs.filter(x=>!frozen.has(x))];
 const count=P=>P.reduce((a,x,i)=>a+Number(B(x,P[(i+1)%P.length])),0);
 const rest=vs.filter(x=>!fixed.includes(x));let P;
 for(let tries=0;tries<200;tries++){
   for(let j=1;j<rest.length;j++){const h=f(j+1);[rest[j],rest[h]]=[rest[h],rest[j]];}
   P=[...fixed,...rest];
   if(count(P)<=l+(ear?2:0))break;
 }
 if(count(P)>l+(ear?2:0)||count(H)<l+1)throw Error("endpoints");
 function ok(P){
   if(count(P)===l+1)return true;
   if(ear&&count(P)===l+2){const Q=P.filter((_,i)=>i!==1);if(count(Q)!==l+2)throw Error("shortcut");return true;}
   return false;
 }
 let done=ok(P);for(let i=fixed.length;!done&&i<q;i++){
   for(let j=P.indexOf(H[i]);j>i&&!done;j--){
     const before=count(P);[P[j-1],P[j]]=[P[j],P[j-1]];
     if(Math.abs(count(P)-before)>2)throw Error("hop");
     done=ok(P);
   }
 }
 if(!done)throw Error("interpolate"); high++;
}
console.log({geom,high,low});
```
