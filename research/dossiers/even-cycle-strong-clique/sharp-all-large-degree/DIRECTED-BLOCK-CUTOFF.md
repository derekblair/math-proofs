# Directed block stitching improves the even-cycle strong-clique cutoffs

**Written proof, not yet in Lean.** Put K=k−1≥200. The sharp
maximum in a finite C_(2k)-free host is (2k−1)(Δ−k+1) whenever
```
                        Δ ≥ 7K−floor(K/48)+1.
```
This improves the existing Lean-verified denominator 56.
For the stronger target Δ≥7K−floor(K/2)+1, the sharp bound
also follows whenever the usual prioritized maximum matching
has maximum missing-heavy-root degree D with 15D+45≤8K.
This improves the prior capped range 5D+15≤2K and does
not assume that the matching attains its cardinality cap.
The **unrestricted** half-K cutoff remains open.

Use the heavy-root decomposition and notation from the
[prior sharp proof](README.md): n=2K+1, q heavy roots,
deficit l=n−q, paired heavy mates, and light matching pairs
(padded to l slots when needed). The complement on heavy
roots has b edges. For q>k, the weighted path bound gives
2b≤ql. For l≥4 the density-only sufficient budget is
lΔ≥6Kl+b+1 when q≥2. The all-heavy, deficit-one, and
q≤k cases use the earlier results unchanged.

## One directed arc per ordered pair of path blocks

Take B vertex-disjoint nonempty physical paths, each with
an arbitrary orientation. A singleton supplies the same
entry and exit. Join block i to block j by a directed arc
if the exit of i is adjacent in the host to the entry
of j, for i≠j. Distinct blocks have distinct entries and
distinct exits, including singleton blocks. If every anchor
misses at most D other anchors, each indegree and outdegree
is at least B−1−D, even with mixed path lengths. Hence
B≥2D+2 gives minimum semidegree at least B/2.
[Woodall's directed Ore theorem](https://doi.org/10.1112/plms/s3-24.4.739)
then supplies a directed Hamilton cycle. Concatenating the
oriented paths gives the exact total vertex length in the
ambient graph. In the applications the total length is at
least 2k≥3. No extra connector is consumed. This replaces
the requirement for all possible undirected cross edges
or a singleton reservoir preallocated for stitching.

## A missing-degree cap of roughly 8K/15

Suppose 15D+45≤8K. For 2≤l≤7K/10, put m=floor(l/3)+1
and j=3m−(l+1), so 0≤j≤2. Call a light pair rich if either
endpoint has **at least 2m** ambient contacts to heavy mates.
If at least m light pairs are rich, take one such port from
each of m distinct pairs. Greedily allocate two unused
contacts per port; fewer than 2m contacts have been allocated
before the last choice. This gives m disjoint 5-vertex
paths root–mate–port–mate–root. Fill with q−2m−j unused
roots as singleton blocks, omitting exactly j roots. The
numbers of blocks and vertices are
```
            B=q−m−j,       V=q+3m−j=q+l+1=2k.
```
The resource bounds q≥2m+j and B≥2D+2 follow from
q=2K+1−l≥13K/10+1, m≤l/3+1, j≤2; in particular
B≥16K/15−2 while 2D+2≤16K/15−4. All anchors are heavy
roots. The block lemma yields a forbidden cycle. Thus at
most floor(l/3) light slots are rich.

The [paired contact count](GainHundredSmallBudget.lean) can
be used with the new nonrich bound p=2m−1 in place of
floor(q/2). Explicitly, a rich slot costs at most (n−2)+q
in selected heavy-mate contacts plus outside selected edges.
A nonrich slot costs at most (n−2)+p by the same augmentation:
without outside edges it has at most 2p, and with outside
edges one side's mate contacts vanish, except that if both
sides have outside edges their total outside incidence is
at most 2. The nonrich bound applies because p≤n−2 and
the usual heavy-mate exclusions are unchanged. More
directly substitute p in [the nonrich-pair lemma](GainHundredNonrichPair.lean),
whose upper expression is p+max(n−2,p). Empty padded slots
only improve the bound. The saving below the all-rich budget
is at least
```
  (l−floor(l/3))(q−p)
     ≥ (2/3)l(2K−5l/3) ≥ (5/9)lK ≥ l floor(K/2).
```
Counting internal light-pair edges and combining the root
incidences as in [the capped proof](SharpHalfTwoFifths.lean)
leaves the exact sufficient inequality
```
             b+choose(l,2) ≤ l(Δ−6K+floor(K/2)).
```
The left is at most lK by 2b≤ql, and the right at least
l(K+1) at the half-K target. For l>7K/10 with q>k, use
8q≤15l (since 23l>16.1K≥16K+8) and D≤8K/15. Thus
2b≤qD≤Kl. Consequently b+1≤l(ceil(K/2)+1), and the
density-only budget applies. This proves the capped theorem.

## Uncapped deficits up to floor(K/24)

For 2≤l≤floor(K/24), q≥47l+1. Follow the earlier
cover-or-matching split, now with D=floor(3q/7). Let r count
the roots whose missing degree exceeds D. The handshake
bound gives r<7l/3. The low set has q−r roots. By the prior
split, there is either a missing-edge cover of size
c≤2l+3r−2, or a matching of l+r missing pairs inside
the low set.

* **Cover:** c<9l−2, so with m'=floor(l/3)+1 all the prior
  rich-pair geometry inequalities
  5c+4m'+floor(l/2)≤q, 3c+2m'+4≤q, and
  2m'+c≤floor(q/2)+1 follow from q≥47l+1.
  The existing cover argument gives at most floor(l/3)
  rich pairs for the prior floor(q/2) endpoint cap.
* **Missing matching:** If a light endpoint meets two low
  heavy mates in the ambient graph, reserve their two roots
  and the resulting five-vertex return path. Drop at most
  two matching edges incident to these roots, and choose
  m=l+r−2 remaining missing pairs. Use one distinct free
  common neighbor per pair to lift it to a 3-vertex path,
  as in [the verified lift](MissingPairWords.lean). The pool
  has at least k choices per missing pair, and m≤k here.
  Take the leftover low roots as singletons. The blocks have
  q−r+m+3 = 2k vertices in total and
  B=q−r−m−1=q−l−2r+1 blocks. Because q−2D≥q/7 and
  l+2r+1<17l/3+1≤q/7, B≥2D+2. The directed stitching
  contradicts C_(2k)-freeness. Thus every light endpoint
  meets at most r+1≤floor(q/2) mates in total.

Both branches yield the half-K saving by the prior small-window
incidence argument, since q≥3 floor(K/2). In particular this
window also works at the weaker denominator-48 degree bound.
For l>floor(K/24) and q>k, put g=floor(K/48).
Then l≥2g+1 and q≤2(K−g). The existing path bound gives
b≤l(K−g). Hence b+1≤l(K−g+1), enough for the density-only
budget at Δ≥7K−g+1. The previously verified hairy clique
attains the result. None of the old Lean theorems is claimed
to verify the new directed assembly or improved thresholds.

The exact script below checks 489,039 rich-window, 209,659
large-window, 27,713 uncapped-window parameter tuples and
500 directed-path stitching fixtures. These are controls,
not the source of the asymptotic inequality.
```js
const fail=()=>{throw Error("directed cutoff geometry")};let rich=0,window=0,large=0,cycles=0;
for(let K=200;K<=1200;K++)for(let l=2;l<K;l++){
 const q=2*K+1-l, m=Math.floor(l/3)+1, j=3*m-(l+1),D=Math.floor((8*K-45)/15);
 if(10*l<=7*K){
   if(q<2*m+j||q-m-j<2*D+2)fail();
   if((l-Math.floor(l/3))*(q-2*m+1)<l*Math.floor(K/2))fail();
   rich++;
 }else{if(q*D>K*l)fail();large++;}
 if(24*l<=K){
   const d=Math.floor(3*q/7),r=Math.floor((7*l-1)/3),c=2*l+3*r-2;
   if(q-2*d<l+2*r+1||l+r-2>K+1||2*(r+1)>q)fail();
   if(5*c+4*m+Math.floor(l/2)>q||3*c+2*m+4>q||2*m+c>Math.floor(q/2)+1)fail();
   window++;
 }
}
let seed=123443;const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
for(let sample=0;sample<500;sample++){
 const d=rng(4),b=2*d+2+rng(3),paths=[];let n=0;
 for(let i=0;i<b;i++)paths.push(Array.from({length:1+rng(4)},()=>n++));
 const A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i!==j));
 const ends=[...new Set(paths.flatMap(p=>[p[0],p.at(-1)]))],z=Array(n).fill(0),own=Array(n);
 paths.forEach((p,i)=>p.forEach(v=>own[v]=i));
 for(let k=0;k<5*ends.length;k++){
   const u=ends[rng(ends.length)],v=ends[rng(ends.length)];
   if(own[u]!==own[v]&&A[u][v]&&z[u]<d&&z[v]<d){A[u][v]=A[v][u]=false;z[u]++;z[v]++;}
 }
 const adj=(i,j)=>i!==j&&A[paths[i].at(-1)][paths[j][0]];
 let order;
 function go(p,mask){if(p.length===b){if(adj(p.at(-1),0)){order=p;return true;}return false;}
 for(let j=1;j<b;j++)if(!(mask>>j&1)&&adj(p.at(-1),j)&&go([...p,j],mask|1<<j))return true;
 return false;}
 if(!go([0],1))fail();
 const seq=order.flatMap(i=>paths[i]);
 if(new Set(seq).size!==n||seq.some((v,i)=>!A[v][seq[(i+1)%n]]))fail();
 cycles++;
}
console.log({rich,large,window,cycles});
```
