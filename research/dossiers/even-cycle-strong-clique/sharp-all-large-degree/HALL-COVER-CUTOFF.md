# Hall's theorem reduces the unconditional cutoff denominator to 31

**Written result, not yet in Lean.** For K=k−1≥200, the
exact strong-clique maximum in a finite C_(2k)-free host is
(2k−1)(Δ−k+1) as soon as Δ≥7K−floor(K/31)+1. This
improves the [written denominator 48](DIRECTED-BLOCK-CUTOFF.md)
and [verified denominator 56](SharpExtremalFiftySix.lean).
The unrestricted half-K degree cutoff is still open.

## Attach every cover root by minimizing the number of doubled edges

In the usual heavy-core decomposition let q=2K+1−l>k be
the number of heavy roots. The missing-root graph B has no
P_(l+2), by the existing weighted path argument. Assume
2≤l and let C be a vertex cover of B, of size c. Ordinary
ambient edges form a clique on L, the roots outside C.
Set m0=floor(l/3)+1. The prior rich-pair argument chose two
neighbors of each cover root from a single pool, demanding
large common neighborhoods for the forced case. Replace
that constraint by a joint matching.

Suppose there are m0 distinct rich light pairs, where one
endpoint (the port) meets more than floor(q/2) heavy mates.
Assume the two resource inequalities
```
       floor(q/2)+1−c ≥ 2m0,      q ≥ 3c+2m0+2.
```
Reserve in L two distinct roots whose mates meet each port,
greedily and globally without repetitions. Let U be the
remaining clique vertices, so |U|≥2c+2. Build a bipartite
graph with two copies of each cover root as left slots,
and U as right vertices. The edges are the ordinary
ambient adjacencies. Let a maximum matching leave t of
the 2c slots unmatched.

**The Hall deficiency is at most l.** By the deficient
form of Hall's theorem there is a slot subset achieving
the deficiency t. Adding the other copy of any represented
root does not enlarge its neighbor set. Thus some X⊆C
satisfies t=2|X|−|N(X)∩U|. If t≥l+1 then
```
 |X| ≥ ceil((l+1)/2) = floor((l+2)/2),
 |U \ N(X)| = |U|−2|X|+t ≥ l+3.
```
All the cross edges between X and U\N(X) are missing
ambient edges. Alternating vertices of this complete
bipartite subgraph give a missing path of l+2 vertices,
a contradiction. This uses only the maximal ordinary
matching and the forbidden path. In particular t counts
**individual doubled steps**, not twice a number of
locally classified hubs.

Assign an arbitrary distinct unmatched right vertex to
each unmatched slot; enough exist because |U|≥2c+2.
Each added assignment is a missing edge, since an ordinary
edge between an unmatched left and unmatched right vertex
would augment a maximum matching. Thus the 2c assigned
anchor roots give paths through all c cover roots, with
exactly t of their steps requiring expansion. Each missing
pair has at least k common free neighbors by the existing
heavy-root lemma. Use distinct ones to replace its edge
by a two-edge path, since t≤l≤K−1 in our application.

Set R=l+1−t≥1, m=ceil(R/3)≤m0, and j=3m−R∈{0,1,2}.
Use any m of the reserved ports with their fixed anchor
pairs, making m disjoint five-vertex paths via heavy mates.
Restore all other reserved anchors as singletons. The
cover-root paths have anchors in L and cannot overlap the
port paths: the free connectors lie outside the matching,
the mates are all distinct, and all light ports lie
outside the heavy matching pairs. Include every remaining
L root as a singleton except for any j of the ≥2 unused
unreserved vertices. Since L is an ordinary clique,
concatenation gives a simple cycle of length
```
                      q−j+t+3m=q+l+1=2k.
```
(The parameters below give well over two blocks.) Therefore
there cannot be m0 rich pairs. The old edge budget now gives
a saving of at least l floor(q/3) over the coupled count,
and hence the half-K cutoff throughout this small-deficit
window when q≥3 floor(K/2).

## Uncapped window and global assembly

For 2≤l and q≥30l+1, take D=floor(2q/5), and let r be the
number of roots exceeding D in missing degree. By the
existing handshake bound, r<5l/2, so in integers
l+2r+1≤6l. Use the same cover-or-matching dichotomy:
either a cover C of size c≤2l+3r−2, or a missing matching
of at least l+r edges in the low root set.

* In the cover case, c<19l/2−2 and m0≤l/3+1. Thus
  3c+2m0+2 < 175l/6−2 < q and
  2c+4m0 < 61l/3 < q; these imply the two Hall-cover
  resource bounds above.
* In the missing matching case, the directed block
  construction from [the preceding proof](DIRECTED-BLOCK-CUTOFF.md)
  works because q−2D≥q/5≥6l≥l+2r+1. As in that proof,
  two low mate contacts would reserve a return path;
  lift l+r−2 other pairs and stitch an exact 2k-cycle.
  Here l+r−2≤k by q≥30l+1 and q+l=2K+1.
  All light endpoints therefore meet at most r+1
  heavy mates, and r+1≤floor(q/2).

In both cases the existing incidence arithmetic pays
the half-K saving: q≥3 floor(K/2) holds because
31l≤2K and q=2K+1−l. Notice that the new Hall replacement
reduces the cover geometry from roughly 5c to 3c,
allowing a different optimal missing-degree split.

Finally take g=floor(K/31). If 2≤l≤2g, then q≥30l+1,
so the stronger small-window result applies. If l>2g
and q>k, then q≤2(K−g) and the earlier path bound
2b≤ql gives b+1≤l(K−g+1) (here l≥4).
The [density-sensitive count](DensitySensitiveUpper.lean)
works at Δ≥7K−g+1. The all-heavy, deficit-one, and few-root
cases and the attaining hairy clique are unchanged.

Exact controls: 124,269 cutoff parameter tuples and
15,000 ordinary matching versus Hall deficiency checks,
including 19 actual alternating-path witnesses.
The new theorem and Hall allocation are not in Lean.
No priority or independent review claim.
```js
let geom=0,hall=0,witness=0,seed=175011;
const die=()=>{throw Error("cover matching geometry")};
const f=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
for(let K=200;K<=2000;K++){
 const g=Math.floor(K/31);
 for(let l=2;l<=2*g;l++){
  const q=2*K+1-l,r=Math.floor((5*l-1)/2),c=2*l+3*r-2,m=Math.floor(l/3)+1,D=Math.floor(2*q/5);
  if(q<30*l+1||q<3*c+2*m+2||Math.floor(q/2)+1-c<2*m||q-2*D<l+2*r+1||l+r-2>K+1)die();
  geom++;
 }
}
for(let it=0;it<15000;it++){
 const c=1+f(7), B=2*c+f(5),l=2+f(10), a=Array.from({length:c},()=>Array.from({length:B},()=>f(2)));
 let t=0,X=[];
 for(let s=0;s<1<<c;s++){
   const z=a.map((_,i)=>i).filter(i=>s>>i&1), w=a[0].map((_,j)=>j).filter(j=>z.some(i=>a[i][j]));
   const d=2*z.length-w.length;if(d>t){t=d;X=z;}
 }
 const V=Array(B).fill(-1);
 const aug=(i,seen)=>a[i>>1].some((e,j)=>{if(!e||seen[j])return false;seen[j]=true;
 if(V[j]<0||aug(V[j],seen)){V[j]=i;return true;}return false;});
 for(let i=0;i<2*c;i++)aug(i,Array(B).fill(false));
 const current=V.filter(v=>v>=0).length;
 if(2*c-current!==t)die();
 if(t>=l+1){
   const U=a[0].map((_,j)=>j).filter(j=>X.every(i=>!a[i][j]));
   const left=Math.floor((l+2)/2),right=l+2-left;
   if(X.length<left||U.length<right)die();
   for(let i=0;i<left;i++)if(a[X[i]][U[i]]||i+1<right&&a[X[i]][U[i+1]])die();
   witness++;
 }
 hall++;
}
console.log({geom,hall,witness});
```
