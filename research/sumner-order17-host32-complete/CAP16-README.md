## Order 16, host 31

Run `sh replay.sh` with a C++20 compiler, Node.js, Python 3, GNU coreutils,
and a writable TMPDIR. The capsule is a complete finite replay rather
than a bundled large raw roster. Set JOBS to 1–6; default is 4. The
script independently compares the CSP-pruned and ordinary exact
literal outputs on 360 skeletons, then regenerates all 32 shards,
widens on exactly the declared residuals, compares every pinned
output hash, and reruns the independent census, canonical, roster and
median model audits.

The replay can use several cores for several minutes, up to ~1 GB per
concurrent adaptive worker, and hundreds of MB of scratch disk.
High-water resources depend on Node and the compiler. It does not
need network access, external tool calls, or third party theorem
premises beyond the explicit primary mathematical references in
PROOF.md. This is not a formal Lean certificate. No arbitrary order,
host 30, or downstream deficit-class theorem is claimed here.
# Order 16, host 31: independent finite verification method

Goal: prove every tournament on 31 vertices contains every oriented tree of
order 16. This is a finite written/computational verification, not an
end-to-end Lean formalization or a historical priority claim. Proof status
is stated in AUDIT.log and replay receipts; a nonempty final open roster is
an unproved case, not a tournament counterexample.

## Analytic scope and branch caps

Outside the hard leaf window 7 through 13, the Dross–Havet few-leaf
bound ceil(3(n+ell)/2-2) is at most 31 for ell≤6. If ell=14, the two
internal vertices are adjacent; take the directed connecting edge as a
consecutive median core. All 14 pendant jobs are singletons, each with
attachment offset at most 1. A side with b jobs needs at most 2b external
vertices, so including the core uses at most 30 seats. For ell=15, the
underlying star is a bi-arborescence with cap n+ell−1=30 (mixed signs
allow one less). Tournament monotonicity permits extra seats.

The robust scan and adaptive replay deliberately do not use the recent
Mat bounds, any order-16 theorem, or historical numerical capacities
at orders 8–15. Branch caps are minima of the following independently
applicable results and actual recursive median-spine certificates.

* [Dross–Havet, On the unavoidability of oriented trees](https://arxiv.org/abs/1812.05167):
  their few-/many-leaf bounds ceil(3(n+ell)/2−2) and
  ceil((9n−5ell−9)/2), general ceil((42n−47)/16), and Corollary 14
  cap n+ell−2 for a mixed in/out bi-arborescence and n+ell−1 for pure.
  The code's monotone test checks that each branch at a candidate center
  is consistently directed, with its own entire orientation either
  toward or away from that center.
* [Havet–Thomassé, Oriented Hamiltonian Paths in Tournaments](https://www.sciencedirect.com/science/article/pii/S0095895699919457):
  path seat count n except for antidirected n=3,5,7, where n+1 suffices
  by selecting an n-subtournament not equal to the exceptional regular
  one, or by the usual n+1 path theorem. If every n-deletion of an
  (n+1)-tournament were regular, removing a vertex would change all
  other outdegrees by their distinct incidence bits; any fixed vertex
  would have constant incidence to every other vertex, incompatible
  with a tournament having this at every vertex for n+1≥3.
* [Céroi–Havet, Trees with three leaves are (n+1)-unavoidable](https://www.sciencedirect.com/science/article/pii/S0166218X03003664):
  for three leaves n≥5 cap n+1 (the exceptional pure three-leaf
  star at n=4 uses 6); for four leaves cap 2n−2. Stars and double
  stars are as above, so every order 3–7 tree has cap 2n−2;
  a singleton or oriented edge uses 1 or 2. The adaptive fallback
  also uses the standard mixed 3-leaf star cap five at n=4; one
  vertex of outdegree 2 or 3 exists in all tournaments of order5
  (otherwise scores lie in {0,1,4}, with at most one score4; this
  cannot sum to 10), and the resulting vertex accommodates the
  2/1 split or by reversal the 1/2 split. More directly, if no
  score2 or 3 then at most one vertex has score4, and the total
  is at most 4+4=8.

For a consecutive directed core path P in a median host order, a job
of size b and cap u attached at distance d from its lane endpoint
retains at least ceil((W+d)/2)−d compatible outside seats on a lane of
width W, before consuming earlier jobs. At cumulative order X
including that job, sufficient is W≥2X+2(u−b)+d−1. Sort offsets
2(u−b)+d nonincreasing; adjacent inversion exchange cannot improve
the maximum prefix demand, and the final prefix in each tie binds.
Recursively computed branch caps use strictly smaller trees. Accepted
recursive and top-level paths recompute partitions and inequalities
with a separately sorted literal verifier. A vertex in the selected
neighbor lane attaches correctly regardless of the root's image.

## Orientation pruning by a tree CSP

With topology-only branch caps from the same named bounds, at a
vertex v a width-one median center test depends solely on the local
mask of signs around v. A width-two directed-edge core test on uv
depends solely on the local masks at u and v; the sign of uv fixes the
order of the core, and all other jobs come from known unsigned cuts.
Every orientation that passes either test is certified. To enumerate
the orientations passing neither test anywhere, root the unsigned
tree at an arbitrary stored vertex. At each vertex the DP index is
its full local sign mask. If its width-one check succeeds, store zero.
Otherwise for each child sum over mutually consistent sign masks
failing their shared edge-core test, and multiply child counts. Thus
the DP is exact by independence of disjoint child subtrees. Walk that
same decision structure, skipping zero counts, to emit each surviving
orientation once. Fix the first stored edge's sign (incident to the
root), choosing one representative from each pair of global literal
reversals. The emitted count must be half the all-failure DP count.
The local tests are invariant under sign-preserving isomorphism and
globally swapping all directions and the two lane sides. Therefore no
entire failure class is lost by this filter or the first-edge rule.

Unsigned rooted child multisets generate all 19,320 size-16 topologies
after taking the invariant center key. The 15,434 topologies in the
leaf window are partitioned by canonical index modulo 32, and no orbit
can cross between two skeletons. For retained orientations, take the
smallest prefix-free signed code over the one or two underlying
centers and global reversal. Only one representative with this key is
tested. The remaining direct proof, on the emitted candidates, uses
size caps, analytic named bounds, signed refinements and recursive
median-spine checks. The reported 'total' per shard is *the post-CSP
candidate count*, never an estimate of the full universe. The full
independent Burnside/dissymmetry counters give 80,173,179 hard-window
reversal classes and 120,441,076 overall.

## Actual width-31 fallback and independent audit

Every direct proof miss is tried at actual host width 31, first using
adaptive central blocks of widths 3–6. For each fixed split L+h+R=31,
cover every exact ordered median model of width h. An independent
median-score check verifies model completeness. Each successful pattern
certifies its core injection and remaining actual branch components,
signed attachment arcs and exact feedback constraints with the known
core-neighbor counts subtracted. That computation is an actual local
host-31 replay, not downward use of a larger-host witness.

An independent Python audit computes a separate leaf census for all
unsigned topologies and oriented tree/reversal classes, checks exact
per-shard coverage envelopes and all file digests, checks the directed
trees and leaf counts, and constructs a separate rooted signed grammar
with diameter-based center detection to show all emitted residual
classes are unique across the entire scan. It independently computes
ordered median model counts by testing every permutation, and checks
all receipt keys, splits, exact h counts and open classes. Mathematical
trust boundaries are the cited branch bounds, median feedback
inequalities, invariant canonicalization, one-shot finite search
and verified replay. No end-to-end Lean claim follows.

## Priority and independent status

[Ahmet Tahir Mat, Computer-assisted verification of Sumner's conjecture
through order sixteen (Nov. 30, 2026)](https://doi.org/10.5281/zenodo.24663659)
claims the stronger optimal host-30 upper bound, with the same order-16
class census, using a different finite calculation. This independent
host-31 computation neither relies on that preprint nor claims to be a
new bound. Its intended use is as a separately replayable local premise
for work on larger oriented-tree families.
// Independent arithmetic for the deficit-16 partial result.
const U=[0,1,2,4,6,8,10,15,17,19,20,22,23,24,26];
function assert(ok,message){if(!ok)throw Error(message);}
for(let e=0;e<=14;e++){
 function partitions(rem,min,jobs){
  if(!rem){
   if(jobs.length>13)return;
   let p=0;
   for(const b of jobs.slice().sort((a,b)=>(U[b]-b)-(U[a]-a))){
    p+=b;assert(p+U[b]-b<=13+e,"Inward centered partition");
   }
   return;
  }
  for(let s=min;s<=Math.min(13,rem);s++)partitions(rem-s,s,[...jobs,s+1]);
 }
 partitions(e,1,[]);
}
for(let k=1;k<=14;k++)for(let b=1;b<=14-k;b++)assert(U[b]-b+Math.ceil(k/2)<=13,"Inward allowance for outward arm");
for(const n of [29,30,31])for(let b=2;b<=15;b++){
 const d=n-16,pre=n+1-b;
 const cutoff=[[15,10],[20,11],[22,12],[25,13],[26,14],[27,15]].find(([m,k])=>pre>=m&&pre-k<=d);
 assert(cutoff,"Missing predecessor");
 const sum=d+1+pre-cutoff[1]+1;
 assert(sum>pre||(n===29&&b===2&&sum===pre),"Unaccounted predecessor equality");
}
const M=14;
function coeff(type,m){
 const f=[1n];
 for(let t=1;t<=m;t++){
  let sum=0n;
  for(let j=1;j<=t;j++)for(let b=1;b<=j;b++)if(j%b===0)sum+=BigInt(b)*(type[b]||0n)*f[t-j];
  assert(sum%BigInt(t)===0n,"Euler transform divisibility");
  f[t]=sum/BigInt(t);
 }
 return f;
}
const R=[0n,1n];
for(let b=2;b<=M+1;b++)R[b]=coeff(R.map(x=>2n*x),b-1)[b-1];
const H=b=>(BigInt(b)*2n**BigInt(b-1)+(b%2?2n**BigInt((b-1)/2):0n))/2n-([3,5,7].includes(b)?BigInt(b+1):0n);
const O=coeff(R,M),I=coeff([0n,...R.slice(2)],M),N=coeff([0n,...R.slice(2).map((a,i)=>a-H(i+2))],M);
const strict=I.reduce((a,v,e)=>a+v*O[M-e],0n),structural=I.reduce((a,v,e)=>a+(v-N[e])*O[M-e],0n);
assert(strict===4485531429n&&structural===2322512160n,"Raw census");
const lowerResidual=[0n,0n,40415n*N[2],1435n*N[3],143n*N[4],15n*N[5],3n*N[6]].reduce((a,x)=>a+x);
assert(lowerResidual===200214n,"Lower residual");
function binomial(n,k){let x=1n;for(let j=1;j<=k;j++)x=x*(n-BigInt(j-1))/BigInt(j);return x;}
const A=Array.from({length:17},()=>new Map()),F=Array.from({length:17},()=>new Map());
A[1].set(1,1n);F[1].set(1,1n);
function add(bin,k,c){bin.set(k,(bin.get(k)||0n)+c);}
for(let b=2;b<=16;b++){
 let rows=Array.from({length:b},()=>new Map());
 rows[0].set("0,0",1n);
 for(let child=1;child<b;child++)for(const [leaves,count] of A[child]){
  const next=rows.map(x=>new Map(x));
  for(let t=0;t<b;t++)for(const [k,p] of rows[t]){
   const [l,q]=k.split(",").map(Number);
   for(let z=1;t+z*child<b;z++)add(next[t+z*child],(l+z*leaves)+","+Math.min(2,q+z),p*binomial(2n*count+BigInt(z)-1n,z));
  }
  rows=next;
 }
 for(const [k,c] of rows[b-1]){
  const [l,q]=k.split(",").map(Number);
  add(A[b],l,c);add(F[b],l+Number(q===1),c);
 }
 assert([...F[b].values()].reduce((a,x)=>a+x)===(b===16?coeff(R.map(x=>2n*x),15)[15]:R[b]),"Rooted leaf inventory");
}
const cap28=[...F[15]].filter(([l])=>l>=6&&l<=12).reduce((a,[,x])=>a+x,0n);
assert(cap28===545626220n,"Order-15 inward leaf window");
const zeroOut=2340535n,cap27=cap28+F[15].get(5)+F[15].get(13);
const all=strict+1051052640n,open=zeroOut+lowerResidual+cap28;
const result={strict,structural,all,zeroOut,lowerResidual,cap28,cap27,open,
 stable:all-open,order30:all-open-3n,order29:all-36n-zeroOut-lowerResidual-cap27};

function countOrientedUnrooted(b){
 const absolute=new Map(F[b]);
 for(let j=1;j<b;j++)for(const [l,x] of A[j])for(const [k,y] of A[b-j])add(absolute,l+k,-x*y);
 if([...absolute.values()].some(v=>v<0))throw Error("Negative unrooted count");
 const fixed=new Map();
 if(b%2===0){
  for(const [l,x] of A[b/2])add(fixed,2*l,x);
 }else{
  const target=(b-1)/2, sides=Array.from({length:target+1},()=>new Map());
  sides[0].set(0,1n);
  for(let j=1;j<=target;j++)for(const [l,x] of A[j])for(let t=target;t>=j;t--){
   for(let q=1;q*j<=t;q++)for(const [k,y] of sides[t-q*j])add(sides[t],k+l*q,y*binomial(x+BigInt(q)-1n,q));
  }
  for(const [k,x] of sides[target])add(fixed,2*k,x);
 }
 const reversal=new Map([...absolute].map(([l,v])=>{
  const u=v+(fixed.get(l)||0n);
  if(u%2n)throw Error("Reversal orbit parity");
  return [l,u/2n];
 }));
 return {absolute,fixed,reversal};
}
function range(profile,min,max){
 return [...profile].filter(([l])=>l>=min&&l<=max).reduce((a,[,x])=>a+x,0n);
}
const checkOrder=[8,9,10].map(b=>range(countOrientedUnrooted(b).absolute,2,b-1));
if(checkOrder.toString()!=="1376,5743,24635")throw Error("Unrooted published totals");
const order15=countOrientedUnrooted(15);
const result15={
 n:15,validation:checkOrder,
 entireAbsolute:range(order15.absolute,2,14),
 entireReversal:range(order15.reversal,2,14),
 windowAbsolute:range(order15.absolute,6,12),
 windowFixed:range(order15.fixed,6,12),
 windowReversal:range(order15.reversal,6,12),
 leafWindow:[...order15.absolute].sort((a,b)=>a[0]-b[0]).filter(([l])=>l>=6&&l<=12).map(([l,count])=>({l,count,fixed:order15.fixed.get(l)||0n,reversal:order15.reversal.get(l)}))
};
console.log(JSON.stringify(result15,(_,x)=>typeof x==="bigint"?String(x):x));

const c16=countOrientedUnrooted(16);
console.log(JSON.stringify({
 n:16, entireAbsolute:range(c16.absolute,2,15), entireReversal:range(c16.reversal,2,15),
 windowAbsolute:range(c16.absolute,7,13),windowFixed:range(c16.fixed,7,13),windowReversal:range(c16.reversal,7,13),
 allLeaves:[...c16.absolute].sort((a,b)=>a[0]-b[0]).map(([l,c])=>({l,absolute:c,fixed:c16.fixed.get(l)||0n,reversal:c16.reversal.get(l)}))
},(_,x)=>typeof x==="bigint"?String(x):x));
{"n":15,"validation":["1376","5743","24635"],"entireAbsolute":"50235931","entireReversal":"25119554","windowAbsolute":"41196532","windowFixed":"2508","windowReversal":"20599520","leafWindow":[{"l":6,"count":"13317470","fixed":"1298","reversal":"6659384"},{"l":7,"count":"14310512","fixed":"0","reversal":"7155256"},{"l":8,"count":"9085516","fixed":"928","reversal":"4543222"},{"l":9,"count":"3512568","fixed":"0","reversal":"1756284"},{"l":10,"count":"837421","fixed":"255","reversal":"418838"},{"l":11,"count":"122336","fixed":"0","reversal":"61168"},{"l":12,"count":"10709","fixed":"27","reversal":"5368"}]}
{"n":16,"entireAbsolute":"240872654","entireReversal":"120441076","windowAbsolute":"160341980","windowFixed":"4378","windowReversal":"80173179","allLeaves":[{"l":2,"absolute":"16384","fixed":"128","reversal":"8256"},{"l":3,"absolute":"513248","fixed":"0","reversal":"256624"},{"l":4,"absolute":"5087232","fixed":"1400","reversal":"2544316"},{"l":5,"absolute":"22590864","fixed":"0","reversal":"11295432"},{"l":6,"absolute":"52322280","fixed":"3584","reversal":"26162932"},{"l":7,"absolute":"68922208","fixed":"0","reversal":"34461104"},{"l":8,"absolute":"54502574","fixed":"3134","reversal":"27252854"},{"l":9,"absolute":"26762632","fixed":"0","reversal":"13381316"},{"l":10,"absolute":"8304588","fixed":"1090","reversal":"4152839"},{"l":11,"absolute":"1633720","fixed":"0","reversal":"816860"},{"l":12,"absolute":"201180","fixed":"154","reversal":"100667"},{"l":13,"absolute":"15078","fixed":"0","reversal":"7539"},{"l":14,"absolute":"650","fixed":"8","reversal":"329"},{"l":15,"absolute":"16","fixed":"0","reversal":"8"}]}
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <fstream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,16>;
int cnt(int s){return popcount(unsigned(s));}
int fst(int s){return countr_zero(unsigned(s));}
struct Tree {
  A adj{}, out{};
};
struct Code{U bits; int len;};
Code encode(const Tree& T,int W,int v,int p=-1,bool flip=false){
  array<pair<int,U>,16> P{};
  int k=0;
  for(int V=T.adj[v]&W;V;V&=V-1){
    int w=fst(V); if(w==p)continue;
    auto [b,l]=encode(T,W,w,v,flip);
    // Prefix-free data: 1 child marker, one sign bit, then child's data
    // without the sentinel; 0 terminates a node. Sentinel distinguishes codes.
    b=(U(1)<<l)|(U(((T.out[v]>>w)&1)^flip)<<(l-1))|(b&((U(1)<<(l-1))-1));
    P[k++]={l+1,b};
  }
  sort(P.begin(),P.begin()+k);
  U bits=1;int len=1;
  for(int i=0;i<k;i++){auto [m,b]=P[i];bits=(bits<<m)|b;len+=m;}
  return {bits<<1,len+1};
}
int centers(const Tree&T,int W){
 while(cnt(W)>2){
   int rem=0;for(int Z=W;Z;Z&=Z-1){int q=fst(Z);if(cnt(T.adj[q]&W)>1)rem|=1<<q;}
   assert(rem);W=rem;
 }
 return W;
}
U can(const Tree&T,int W,int C,bool use_rev=true){
 U key=~U(0);
 for(int Q=C;Q;Q&=Q-1){
   key=min(key,encode(T,W,fst(Q)).bits);
   if(use_rev)key=min(key,encode(T,W,fst(Q),-1,true).bits);
 }
 return key;
}
int general(int n){
 if(n<=2)return n;
 if(n<=7)return 2*n-2;
 return (42*n-47+15)/16;
}
int collect(const Tree& T,int W,int v,int p){
  int ans=1<<v;
  for(int S=T.adj[v]&W;S;S&=S-1)if(fst(S)!=p)ans|=collect(T,W,fst(S),v);
  return ans;
}
int raw(const Tree&T,int W){
  int n=cnt(W),L=0; if(n<=2)return n;
  bool anti=true;
  for(int S=W;S;S&=S-1){
    int v=fst(S),deg=cnt(T.adj[v]&W),out=cnt(T.out[v]&W);
    L+=deg==1;if(deg==2&&out==1)anti=false;
  }
  if(L==2)return n+(anti&&(n==3||n==5||n==7));
  int u=min({(42*n-47+15)/16,(3*(n+L)+1)/2-2,(9*n-5*L-9+1)/2});
  if(L==3&&n>=5)u=min(u,n+1);
  if(L==4)u=min(u,2*n-2);
  if(L==n-2)u=min(u,2*n-2);
  if(L==n-1){
    for(int S=W;S;S&=S-1){
      int v=fst(S);if(cnt(T.adj[v]&W)!=n-1)continue;
      int D=cnt(T.out[v]&W);
      u=min(u,2*n-2-(D>0&&D<n-1));
    }
  }
  auto monotone=[&](auto&& self,int v,int p,bool out)->bool{
    for(int S=T.adj[v]&W;S;S&=S-1){
      int w=fst(S);if(w==p)continue;
      if(bool(T.out[v]&(1<<w))!=out||!self(self,w,v,out))return false;
    }
    return true;
  };
  for(int S=W;S;S&=S-1){
    int v=fst(S),d=cnt(T.adj[v]&W),o=cnt(T.out[v]&W);
    bool ok=true;
    for(int Q=T.adj[v]&W;Q;Q&=Q-1){
      int w=fst(Q);
      if(!monotone(monotone,w,v,bool(T.out[v]&(1<<w)))){ok=false;break;}
    }
    if(ok)u=min(u,n+L-1-(o>0&&o<d));
  }
  return u;
}
unordered_map<U,uint8_t> memo;
struct Job{int p,n,u,distance,offset,attach,start,mask;};
struct Stage{array<Job,16> j{}; int k=0,W=0;};
int solve(const Tree&T,int W);
pair<Stage,Stage> lanes(const Tree&T,int W,const vector<int>& P,const array<array<int,16>,16>& branch,const array<array<int,16>,16>& seat){
  Stage L,R;int pathMask=0;
  for(int v:P)pathMask|=1<<v;
  for(int i=0;i<(int)P.size();i++){
    int v=P[i];
    for(int S=T.adj[v]&W&~pathMask;S;S&=S-1){
      int w=fst(S), M=branch[v][w], n=cnt(M),u=seat[v][w];
      bool outward=T.out[v]&(1<<w);
      auto& J=outward?R:L;
      int d=outward?int(P.size())-1-i:i;
      J.j[J.k++]={i,n,u,d,2*(u-n)+d,v,w,M};
    }
  }
  for(auto X:{&L,&R}){
    sort(X->j.begin(),X->j.begin()+X->k,[](auto a,auto b){return a.offset>b.offset;});
    int used=0;
    for(int k=0;k<X->k;k++){const auto& J=X->j[k];used+=J.n;X->W=max(X->W,2*used+J.offset-1);}
  }
  return {L,R};
}
void verify(const Tree&T,int W,const vector<int>& P,const Stage& L,const Stage& R){
  int usedAll=0,path=0;
  for(int i=0;i<(int)P.size();i++){
    int v=P[i];assert(W&(1<<v));assert(!(path&(1<<v)));path|=1<<v;
    if(i)assert(T.out[P[i-1]]&(1<<v));
  }
  usedAll=path;
  for(bool side:{false,true}){
    auto X=side?R:L;int used=0;
    for(int i=0;i<X.k;i++){
      const auto &j=X.j[i];int v=j.attach,w=j.start;
      assert(P[j.p]==v&&!(path&(1<<w))&&(T.adj[v]&(1<<w)));
      assert(bool(T.out[v]&(1<<w))==side);
      int d=side?int(P.size())-1-j.p:j.p;
      int C=collect(T,W,w,v);
      assert(C==j.mask&&cnt(C)==j.n&&j.u>=j.n&&!(usedAll&C));
      // Median order from endpoint v into the actual preceding/following interval.
      assert((X.W+d+1)/2-d-used>=j.u);
      used+=cnt(C);usedAll|=C;
    }
  }
  assert(usedAll==W);
}
int solve(const Tree&T,int W){
  int n=cnt(W);
  if(n<=2)return n;
  U key=can(T,W,centers(T,W));
  if(auto v=memo.find(key);v!=memo.end())return v->second;
  int best=min(raw(T,W),general(n));
  if(best<=n)return memo[key]=best;
  array<array<int,16>,16> branch{},seat{};
  for(int S=W;S;S&=S-1){
    int v=fst(S);
    for(int A=T.adj[v]&W;A;A&=A-1){
      int w=fst(A);
      branch[v][w]=collect(T,W,w,v);
      seat[v][w]=solve(T,branch[v][w]);
    }
  }
  vector<int>P,Q;Stage BL,BR;
  auto dfs=[&](auto&& self,int v,int mask)->void{
    P.push_back(v);mask|=1<<v;
    auto [L,R]=lanes(T,W,P,branch,seat);
    if(int cand=P.size()+L.W+R.W;cand<best){best=cand;Q=P;BL=L;BR=R;}
    if(best>n)for(int S=T.out[v]&W&~mask;S;S&=S-1)self(self,fst(S),mask);
    P.pop_back();
  };
  for(int S=W;S&&best>n;S&=S-1)dfs(dfs,fst(S),0);
  if(!Q.empty())verify(T,W,Q,BL,BR);
  return memo[key]=best;
}
using Table=array<A,16>;
// In a tie of offsets the last prefix is binding, so the bucket sum is exact.
int buckets(const int* weights,int top){
 int z=0,r=0;
 for(int i=top;i>=0;i--)if(weights[i]){
   r+=weights[i];z=max(z,2*r+i-1);
 }
 return z;
}
int pathBound(const Tree&T,int W, const vector<int>&P,int Pmask, const Table&branch,const Table&seat){
 int H=P.size();
 int l[64]{},r[64]{},L=0,R=0;
 for(int i=0;i<H;i++){
   int v=P[i];
   for(int Z=T.adj[v]&W&~Pmask;Z;Z&=Z-1){
     int w=fst(Z),b=cnt(branch[v][w]),off=2*(seat[v][w]-b);
     if(T.out[v]&(1<<w)){off+=H-1-i;assert(off<64);r[off]+=b;R=max(R,off);}
     else {off+=i;assert(off<64);l[off]+=b;L=max(L,off);}
   }
 }
 return H+buckets(l,L)+buckets(r,R);
}
bool scan(const Tree&T,int W,const Table&branch,const Table&seat,bool centerOnly,int threshold){
 vector<int>P;P.reserve(16);
 auto search=[&](auto&& self,int v,int M)->bool{
   P.push_back(v);M|=1<<v;
   int val=pathBound(T,W,P,M,branch,seat);
   if(val<=threshold){
     auto [L,R]=lanes(T,W,P,branch,seat);assert(val==int(P.size())+L.W+R.W);
     verify(T,W,P,L,R);
     P.pop_back();return true;
   }
   if(!centerOnly)for(int S=T.out[v]&W&~M;S;S&=S-1)if(self(self,fst(S),M)){P.pop_back();return true;}
   P.pop_back();return false;
 };
 for(int S=W;S;S&=S-1)if(search(search,fst(S),0))return true;
 return false;
}
int proof(const Tree&T,int W,const Table&branch,const Table&plain){
 constexpr int bound=31;
 if(scan(T,W,branch,plain,true,bound))return 0;
 if(raw(T,W)<=bound)return 1;
 if(scan(T,W,branch,plain,false,bound))return 2;
 Table seat=plain;
 for(int i=0;i<16;i++)for(int Z=T.adj[i];Z;Z&=Z-1){int j=fst(Z);seat[i][j]=min(seat[i][j],raw(T,branch[i][j]));}
 if(scan(T,W,branch,seat,false,bound))return 3;
 for(int i=0;i<16;i++)for(int Z=T.adj[i];Z;Z&=Z-1){int j=fst(Z);seat[i][j]=min(seat[i][j],solve(T,branch[i][j]));}
 if(scan(T,W,branch,seat,false,bound))return 4;
 return 5;
}
int main(int argc,char**argv){
 assert(argc>=4);
 const string path=argv[1];int id=stoi(argv[2]),shards=stoi(argv[3]);
 int limit=argc>=5?stoi(argv[4]):999999;
 assert(0<=id&&id<shards);
 ofstream residue(path);
 constexpr int goal=16,W=(1<<goal)-1;
 vector<vector<int>> child(1);vector<int>size(1,1);
 for(int n=2;n<=goal;n++){
   const int stop=child.size();vector<int>P;
   auto gen=[&](auto&&self,int r,int first)->void{
     if(!r){child.push_back(P);size.push_back(n);return;}
     for(int i=first;i<stop&&size[i]<=r;i++){P.push_back(i);self(self,r-size[i],i);P.pop_back();}
   };
   gen(gen,n-1,0);
 }
 map<U,Tree> skeletons;
 for(int id=0;id<(int)child.size();id++)if(size[id]==goal){
   Tree T;int k=0;
   auto build=[&](auto&&self,int j)->int{int v=k++;for(int i:child[j]){
     int w=self(self,i);T.adj[v]|=1<<w;T.adj[w]|=1<<v;
   }return v;};
   build(build,id);assert(k==goal);
   skeletons.try_emplace(can(T,W,centers(T,W),false),T);
 }
 assert(skeletons.size()==19320);
 long long total=0,out=0;array<array<long long,6>,16> H{};
 int universe=0,scanned=0;
 for(auto const&[s,T0]:skeletons){
   int leaves=0;
   for(int a:T0.adj)leaves+=cnt(a)==1;
   if(leaves<7||leaves>13)continue;
   int index=universe++;
   if(index%shards!=id || scanned>=limit)continue;
   int C=centers(T0,W);vector<pair<int,int>>edges;
   Table branch{},plain{};
   for(int v=0;v<goal;v++)for(int Q=T0.adj[v];Q;Q&=Q-1){
     int w=fst(Q);
     if(w>v)edges.emplace_back(v,w);
     branch[v][w]=collect(T0,W,w,v);plain[v][w]=general(cnt(branch[v][w]));
   }
   assert(edges.size()==goal-1);
   unordered_set<U> seen;
   for(int a=0;a<(1<<(goal-2));a++){
     Tree T=T0;int bits=a<<1; // one fixed edge sign is exhaustive modulo reversal
     for(int i=0;i<(int)edges.size();i++){
       auto [v,w]=edges[i];if(bits&(1<<i))swap(v,w);T.out[v]|=1<<w;
     }
     U key=can(T,W,C); if(!seen.insert(key).second)continue;
     total++;int kind=proof(T,W,branch,plain);H[leaves][kind]++;
     if(kind==5){
       out++;residue<<"{\"key\":\""<<key<<"\",\"weight\":1,\"leaves\":"<<leaves<<",\"adj\":[";
       for(int i=0;i<goal;i++){if(i)residue<<',';residue<<T.adj[i];}
       residue<<"],\"out\":[";
       for(int i=0;i<goal;i++){if(i)residue<<',';residue<<T.out[i];}
       residue<<"]}\n";
     }
   }
   if(++scanned%25==0)cerr<<"scanned "<<scanned<<" total "<<total<<" residual "<<out<<" subbranch memo "<<memo.size()<<'\n';
 }
 cout<<"shard "<<id<<'/'<<shards<<" scanned "<<scanned<<" universe "<<universe<<" total "<<total<<" misses "<<out<<'\n';
 for(int l=7;l<=13;l++){cout<<l;for(long long z:H[l])cout<<' '<<z;cout<<'\n';}
}
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <fstream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,16>;
int cnt(int s){return popcount(unsigned(s));}
int fst(int s){return countr_zero(unsigned(s));}
struct Tree {
  A adj{}, out{};
};
struct Code{U bits; int len;};
Code encode(const Tree& T,int W,int v,int p=-1,bool flip=false){
  array<pair<int,U>,16> P{};
  int k=0;
  for(int V=T.adj[v]&W;V;V&=V-1){
    int w=fst(V); if(w==p)continue;
    auto [b,l]=encode(T,W,w,v,flip);
    // Prefix-free data: 1 child marker, one sign bit, then child's data
    // without the sentinel; 0 terminates a node. Sentinel distinguishes codes.
    b=(U(1)<<l)|(U(((T.out[v]>>w)&1)^flip)<<(l-1))|(b&((U(1)<<(l-1))-1));
    P[k++]={l+1,b};
  }
  sort(P.begin(),P.begin()+k);
  U bits=1;int len=1;
  for(int i=0;i<k;i++){auto [m,b]=P[i];bits=(bits<<m)|b;len+=m;}
  return {bits<<1,len+1};
}
int centers(const Tree&T,int W){
 while(cnt(W)>2){
   int rem=0;for(int Z=W;Z;Z&=Z-1){int q=fst(Z);if(cnt(T.adj[q]&W)>1)rem|=1<<q;}
   assert(rem);W=rem;
 }
 return W;
}
U can(const Tree&T,int W,int C,bool use_rev=true){
 U key=~U(0);
 for(int Q=C;Q;Q&=Q-1){
   key=min(key,encode(T,W,fst(Q)).bits);
   if(use_rev)key=min(key,encode(T,W,fst(Q),-1,true).bits);
 }
 return key;
}
int general(int n){
 if(n<=2)return n;
 if(n<=7)return 2*n-2;
 return (42*n-47+15)/16;
}
int collect(const Tree& T,int W,int v,int p){
  int ans=1<<v;
  for(int S=T.adj[v]&W;S;S&=S-1)if(fst(S)!=p)ans|=collect(T,W,fst(S),v);
  return ans;
}
int raw(const Tree&T,int W){
  int n=cnt(W),L=0; if(n<=2)return n;
  bool anti=true;
  for(int S=W;S;S&=S-1){
    int v=fst(S),deg=cnt(T.adj[v]&W),out=cnt(T.out[v]&W);
    L+=deg==1;if(deg==2&&out==1)anti=false;
  }
  if(L==2)return n+(anti&&(n==3||n==5||n==7));
  int u=min({(42*n-47+15)/16,(3*(n+L)+1)/2-2,(9*n-5*L-9+1)/2});
  if(L==3&&n>=5)u=min(u,n+1);
  if(L==4)u=min(u,2*n-2);
  if(L==n-2)u=min(u,2*n-2);
  if(L==n-1){
    for(int S=W;S;S&=S-1){
      int v=fst(S);if(cnt(T.adj[v]&W)!=n-1)continue;
      int D=cnt(T.out[v]&W);
      u=min(u,2*n-2-(D>0&&D<n-1));
    }
  }
  auto monotone=[&](auto&& self,int v,int p,bool out)->bool{
    for(int S=T.adj[v]&W;S;S&=S-1){
      int w=fst(S);if(w==p)continue;
      if(bool(T.out[v]&(1<<w))!=out||!self(self,w,v,out))return false;
    }
    return true;
  };
  for(int S=W;S;S&=S-1){
    int v=fst(S),d=cnt(T.adj[v]&W),o=cnt(T.out[v]&W);
    bool ok=true;
    for(int Q=T.adj[v]&W;Q;Q&=Q-1){
      int w=fst(Q);
      if(!monotone(monotone,w,v,bool(T.out[v]&(1<<w)))){ok=false;break;}
    }
    if(ok)u=min(u,n+L-1-(o>0&&o<d));
  }
  return u;
}
unordered_map<U,uint8_t> memo;
struct Job{int p,n,u,distance,offset,attach,start,mask;};
struct Stage{array<Job,16> j{}; int k=0,W=0;};
int solve(const Tree&T,int W);
pair<Stage,Stage> lanes(const Tree&T,int W,const vector<int>& P,const array<array<int,16>,16>& branch,const array<array<int,16>,16>& seat){
  Stage L,R;int pathMask=0;
  for(int v:P)pathMask|=1<<v;
  for(int i=0;i<(int)P.size();i++){
    int v=P[i];
    for(int S=T.adj[v]&W&~pathMask;S;S&=S-1){
      int w=fst(S), M=branch[v][w], n=cnt(M),u=seat[v][w];
      bool outward=T.out[v]&(1<<w);
      auto& J=outward?R:L;
      int d=outward?int(P.size())-1-i:i;
      J.j[J.k++]={i,n,u,d,2*(u-n)+d,v,w,M};
    }
  }
  for(auto X:{&L,&R}){
    sort(X->j.begin(),X->j.begin()+X->k,[](auto a,auto b){return a.offset>b.offset;});
    int used=0;
    for(int k=0;k<X->k;k++){const auto& J=X->j[k];used+=J.n;X->W=max(X->W,2*used+J.offset-1);}
  }
  return {L,R};
}
void verify(const Tree&T,int W,const vector<int>& P,const Stage& L,const Stage& R){
  int usedAll=0,path=0;
  for(int i=0;i<(int)P.size();i++){
    int v=P[i];assert(W&(1<<v));assert(!(path&(1<<v)));path|=1<<v;
    if(i)assert(T.out[P[i-1]]&(1<<v));
  }
  usedAll=path;
  for(bool side:{false,true}){
    auto X=side?R:L;int used=0;
    for(int i=0;i<X.k;i++){
      const auto &j=X.j[i];int v=j.attach,w=j.start;
      assert(P[j.p]==v&&!(path&(1<<w))&&(T.adj[v]&(1<<w)));
      assert(bool(T.out[v]&(1<<w))==side);
      int d=side?int(P.size())-1-j.p:j.p;
      int C=collect(T,W,w,v);
      assert(C==j.mask&&cnt(C)==j.n&&j.u>=j.n&&!(usedAll&C));
      // Median order from endpoint v into the actual preceding/following interval.
      assert((X.W+d+1)/2-d-used>=j.u);
      used+=cnt(C);usedAll|=C;
    }
  }
  assert(usedAll==W);
}
int solve(const Tree&T,int W){
  int n=cnt(W);
  if(n<=2)return n;
  U key=can(T,W,centers(T,W));
  if(auto v=memo.find(key);v!=memo.end())return v->second;
  int best=min(raw(T,W),general(n));
  if(best<=n)return memo[key]=best;
  array<array<int,16>,16> branch{},seat{};
  for(int S=W;S;S&=S-1){
    int v=fst(S);
    for(int A=T.adj[v]&W;A;A&=A-1){
      int w=fst(A);
      branch[v][w]=collect(T,W,w,v);
      seat[v][w]=solve(T,branch[v][w]);
    }
  }
  vector<int>P,Q;Stage BL,BR;
  auto dfs=[&](auto&& self,int v,int mask)->void{
    P.push_back(v);mask|=1<<v;
    auto [L,R]=lanes(T,W,P,branch,seat);
    if(int cand=P.size()+L.W+R.W;cand<best){best=cand;Q=P;BL=L;BR=R;}
    if(best>n)for(int S=T.out[v]&W&~mask;S;S&=S-1)self(self,fst(S),mask);
    P.pop_back();
  };
  for(int S=W;S&&best>n;S&=S-1)dfs(dfs,fst(S),0);
  if(!Q.empty())verify(T,W,Q,BL,BR);
  return memo[key]=best;
}
using Table=array<A,16>;
// In a tie of offsets the last prefix is binding, so the bucket sum is exact.
int buckets(const int* weights,int top){
 int z=0,r=0;
 for(int i=top;i>=0;i--)if(weights[i]){
   r+=weights[i];z=max(z,2*r+i-1);
 }
 return z;
}
int pathBound(const Tree&T,int W, const vector<int>&P,int Pmask, const Table&branch,const Table&seat){
 int H=P.size();
 int l[64]{},r[64]{},L=0,R=0;
 for(int i=0;i<H;i++){
   int v=P[i];
   for(int Z=T.adj[v]&W&~Pmask;Z;Z&=Z-1){
     int w=fst(Z),b=cnt(branch[v][w]),off=2*(seat[v][w]-b);
     if(T.out[v]&(1<<w)){off+=H-1-i;assert(off<64);r[off]+=b;R=max(R,off);}
     else {off+=i;assert(off<64);l[off]+=b;L=max(L,off);}
   }
 }
 return H+buckets(l,L)+buckets(r,R);
}
bool scan(const Tree&T,int W,const Table&branch,const Table&seat,bool centerOnly,int threshold){
 vector<int>P;P.reserve(16);
 auto search=[&](auto&& self,int v,int M)->bool{
   P.push_back(v);M|=1<<v;
   int val=pathBound(T,W,P,M,branch,seat);
   if(val<=threshold){
     auto [L,R]=lanes(T,W,P,branch,seat);assert(val==int(P.size())+L.W+R.W);
     verify(T,W,P,L,R);
     P.pop_back();return true;
   }
   if(!centerOnly)for(int S=T.out[v]&W&~M;S;S&=S-1)if(self(self,fst(S),M)){P.pop_back();return true;}
   P.pop_back();return false;
 };
 for(int S=W;S;S&=S-1)if(search(search,fst(S),0))return true;
 return false;
}
int proof(const Tree&T,int W,const Table&branch,const Table&plain){
 constexpr int bound=31;
 if(scan(T,W,branch,plain,true,bound))return 0;
 if(raw(T,W)<=bound)return 1;
 if(scan(T,W,branch,plain,false,bound))return 2;
 Table seat=plain;
 for(int i=0;i<16;i++)for(int Z=T.adj[i];Z;Z&=Z-1){int j=fst(Z);seat[i][j]=min(seat[i][j],raw(T,branch[i][j]));}
 if(scan(T,W,branch,seat,false,bound))return 3;
 for(int i=0;i<16;i++)for(int Z=T.adj[i];Z;Z&=Z-1){int j=fst(Z);seat[i][j]=min(seat[i][j],solve(T,branch[i][j]));}
 if(scan(T,W,branch,seat,false,bound))return 4;
 return 5;
}
int unsignedCap(const Tree& T,int W) {
 int n=cnt(W);if(n<=2)return n;
 int l=0;for(int X=W;X;X&=X-1)l+=cnt(T.adj[fst(X)]&W)==1;
 int u=general(n);
 if(l==2)return min(u,n+(n==3||n==5||n==7));
 u=min({u,(3*(n+l)+1)/2-2,(9*n-5*l-9+1)/2});
 if(l==3&&n>=5)u=min(u,n+1);
 if(l==4)u=min(u,2*n-2);
 if(l>=n-2)u=min(u,2*n-2);
 return u;
}
pair<long long,long long> treeCsp(const Tree& T,const function<void(const Tree&)>& emit) {
 constexpr int W=(1<<16)-1;
 vector<int> adj[16];
 Table B{},U{};
 for(int i=0;i<16;i++)for(int J=T.adj[i];J;J&=J-1){
  int j=fst(J),b=collect(T,W,j,i);
  B[i][j]=b;U[i][j]=unsignedCap(T,b);adj[i].push_back(j);
 }
 auto dot=[&](int v,int mask,int ignore,int i,int h,int* L,int* R) {
  for(int j=0;j<(int)adj[v].size();j++){
   int w=adj[v][j];if(w==ignore)continue;
   int b=cnt(B[v][w]),offs=2*(U[v][w]-b);
   if(mask>>j&1)R[offs+h-1-i]+=b;else L[offs+i]+=b;
  }
 };
 vector<pair<long long,long long>> values[16];
 auto root=[&](auto&&self,int v,int parent)->void{
   for(int w:adj[v])if(w!=parent)self(self,w,v);
   values[v].resize(1<<adj[v].size());
   for(int m=0;m<(int)values[v].size();m++){
    int L[64]{},R[64]{};dot(v,m,-1,0,1,L,R);
    if(1+buckets(L,63)+buckets(R,63)<=31)continue;
    long long cx=1, ex=1;
    for(int j=0;j<(int)adj[v].size();j++){
     int w=adj[v][j];if(w==parent)continue;
     int e=find(adj[w].begin(),adj[w].end(),v)-adj[w].begin();
     bool vw=m>>j&1;
     long long cs=0,es=0;
     for(int t=0;t<(int)values[w].size();t++){
      if((t>>e&1)==vw)continue;
      auto [u,b]=values[w][t];cs+=u;
      if(!b||!ex)continue;
      int L[64]{},R[64]{};
      dot(v,m,w,1-vw,2,L,R);dot(w,t,v,vw,2,L,R);
      if(2+buckets(L,63)+buckets(R,63)>31)es+=b;
     }
     cx*=cs;ex*=es;
     if(!cx)break;
    }
    values[v][m]={cx,ex};
   }
 };
 root(root,0,-1);
 long long c=0,e=0;
 for(auto [x,y]:values[0]){c+=x;e+=y;}

 Tree marked=T;
 long long outputs=0;
 using K=function<void()>;
 function<void(int,int,int,const K&)> enumerate=[&](int v,int parent,int mask,const K& done) {
   marked.out[v]=0;
   for(int j=0;j<(int)adj[v].size();j++)if(mask>>j&1)marked.out[v]|=1<<adj[v][j];
   function<void(int)> kids=[&](int j){
     if(j==(int)adj[v].size()){done();return;}
     int w=adj[v][j];
     if(w==parent){kids(j+1);return;}
     int vi=find(adj[w].begin(),adj[w].end(),v)-adj[w].begin();
     bool vw=mask>>j&1;
     for(int t=0;t<(int)values[w].size();t++){
       if((t>>vi&1)==vw||!values[w][t].second)continue;
       int L[64]{},R[64]{};
       dot(v,mask,w,1-vw,2,L,R);dot(w,t,v,vw,2,L,R);
       if(2+buckets(L,63)+buckets(R,63)>31)
         enumerate(w,v,t,[&]{kids(j+1);});
     }
   };
   kids(0);
 };
 for(int m=1;m<(int)values[0].size();m+=2)if(values[0][m].second)
   enumerate(0,-1,m,[&]{outputs++;emit(marked);});
 assert(outputs*2==e);
 return {c,e};
}
int main(int argc,char**argv){
 assert(argc>=4);
 const string path=argv[1];int id=stoi(argv[2]),shards=stoi(argv[3]);
 int limit=argc>=5?stoi(argv[4]):999999;
 assert(0<=id&&id<shards);
 ofstream residue(path);
 constexpr int goal=16,W=(1<<goal)-1;
 vector<vector<int>> child(1);vector<int>size(1,1);
 for(int n=2;n<=goal;n++){
   const int stop=child.size();vector<int>P;
   auto gen=[&](auto&&self,int r,int first)->void{
     if(!r){child.push_back(P);size.push_back(n);return;}
     for(int i=first;i<stop&&size[i]<=r;i++){P.push_back(i);self(self,r-size[i],i);P.pop_back();}
   };
   gen(gen,n-1,0);
 }
 map<U,Tree> skeletons;
 for(int id=0;id<(int)child.size();id++)if(size[id]==goal){
   Tree T;int k=0;
   auto build=[&](auto&&self,int j)->int{int v=k++;for(int i:child[j]){
     int w=self(self,i);T.adj[v]|=1<<w;T.adj[w]|=1<<v;
   }return v;};
   build(build,id);assert(k==goal);
   skeletons.try_emplace(can(T,W,centers(T,W),false),T);
 }
 assert(skeletons.size()==19320);
 long long total=0,out=0;array<array<long long,6>,16> H{};
 int universe=0,scanned=0;
 for(auto const&[s,T0]:skeletons){
   int leaves=0;
   for(int a:T0.adj)leaves+=cnt(a)==1;
   if(leaves<7||leaves>13)continue;
   int index=universe++;
   if(index%shards!=id || scanned>=limit)continue;
   int C=centers(T0,W);vector<pair<int,int>>edges;
   Table branch{},plain{};
   for(int v=0;v<goal;v++)for(int Q=T0.adj[v];Q;Q&=Q-1){
     int w=fst(Q);
     if(w>v)edges.emplace_back(v,w);
     branch[v][w]=collect(T0,W,w,v);plain[v][w]=general(cnt(branch[v][w]));
   }
   assert(edges.size()==goal-1);
   unordered_set<U> seen;
   auto [centerMiss,edgeMiss]=treeCsp(T0,[&](const Tree& T){
     U key=can(T,W,C); if(!seen.insert(key).second)return;
     total++;int kind=proof(T,W,branch,plain);H[leaves][kind]++;
     if(kind==5){
       out++;residue<<"{\"key\":\""<<key<<"\",\"weight\":1,\"leaves\":"<<leaves<<",\"adj\":[";
       for(int i=0;i<goal;i++){if(i)residue<<',';residue<<T.adj[i];}
       residue<<"],\"out\":[";
       for(int i=0;i<goal;i++){if(i)residue<<',';residue<<T.out[i];}
       residue<<"]}\n";
     }
   });
   assert(centerMiss>=edgeMiss);
   if(++scanned%25==0)cerr<<"scanned "<<scanned<<" total "<<total<<" residual "<<out<<" subbranch memo "<<memo.size()<<'\n';
 }
 cout<<"shard "<<id<<'/'<<shards<<" scanned "<<scanned<<" universe "<<universe<<" total "<<total<<" misses "<<out<<'\n';
 for(int l=7;l<=13;l++){cout<<l;for(long long z:H[l])cout<<' '<<z;cout<<'\n';}
}
const adaptive=(()=>{
"use strict";
function pop(n){n=n-((n>>>1)&0x55555555);n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function slots(h){
 const E=[];
 for(let j=2;j<h;j++)for(let i=0;i<j-1;i++)E.push([i,j]);
 return E;
}
function bitIndex(i,j){return (j-1)*(j-2)/2+i;}
function dropFirst(h,word){
 let result=0;
 for(const [i,j] of slots(h))if(i>0&&(word>>>bitIndex(i,j)&1))result|=1<<bitIndex(i-1,j-1);
 return result;
}
function inMasks(h,word,exclude=false){
 const X=new Uint16Array(h);
 for(let j=1;j<h;j++)for(let i=0;i<j;i++){
  if(exclude&&i===0&&j===h-1)continue;
  if(j-i>1&&(word>>>bitIndex(i,j)&1))X[i]|=1<<j;else X[j]|=1<<i;
 }
 return X;
}
function directDP(h,word){
 const incoming=inMasks(h,word), r=new Uint8Array(1<<h);
 for(let S=1;S<r.length;S++){
  let best=0;
  for(let ss=S;ss;ss&=ss-1){
   const low=ss&-ss,v=31-Math.clz32(low),rest=S^low;
   best=Math.max(best,r[rest]+pop(incoming[v]&rest));
  }
  r[S]=best;
 }
 return r;
}
function join(h,records,keepDP=true,verify="none"){
 const prefixMask=(1<<slots(h-2).length)-1;
 const bySuffix=new Map();
 for(const r of records){
  const k=dropFirst(h-1,r.word);
  if(!bySuffix.has(k))bySuffix.set(k,[]);
  bySuffix.get(k).push(r);
 }
 const head=1, tail=1<<(h-1), both=head|tail, E=1<<bitIndex(0,h-1);
 const A=new Uint8Array(1<<(h-2)), B=new Uint8Array(A.length);
 const result=[];
 let candidates=0, invalid=0, forwardOnly=0, bothValid=0, directChecked=0;
 const idTotal=h*(h-1)/2;
 for(const suffix of records){
  const k=suffix.word&prefixMask, prefixes=bySuffix.get(k);
  if(!prefixes)continue;
  const newEdges=suffix.word>>>slots(h-2).length<< (bitIndex(0,h-1)+1);
  for(const prefix of prefixes){
   candidates++;
   const word=prefix.word|newEdges, inbound=inMasks(h,word,true);
   for(let S=0;S<A.length;S++){
    const middle=S<<1, M=middle|both;
    let af=prefix.dp[middle|head]+pop(inbound[h-1]&middle);
    let ab=suffix.dp[(middle|tail)>>>1]+pop(inbound[0]&middle);
    for(let m=S;m;m&=m-1){
     const x=m&-m, v=32-Math.clz32(x);
     const g=pop(inbound[v]&(M^(x<<1)));
     af=Math.max(af,g+A[S^x]);
     ab=Math.max(ab,g+B[S^x]);
    }
    A[S]=af;B[S]=ab;
   }
   const id=idTotal-pop(word)-1;
   const admissible=[A.at(-1)<=id&&B.at(-1)<=id+1,A.at(-1)<=id&&B.at(-1)+1<=id];
   if(admissible[0]&&!admissible[1])forwardOnly++;
   else if(admissible[1])bothValid++;
   else invalid++;
   for(let backward=0;backward<2;backward++){
    const w=word|(backward?E:0);
    if(verify==="all"||(verify==="sample"&&(w%1021===0||w===0))){
     const direct=directDP(h,w);
     if((direct.at(-1)===idTotal-pop(w))!==admissible[backward])throw Error('literal verdict differs');
     if(admissible[backward]&&keepDP){
      for(const [S,val] of direct.entries()){
       const d=(S&both)===both?Math.max(A[S>>>1&(A.length-1)]+1-backward,B[S>>>1&(A.length-1)]+backward):(S&1)?prefix.dp[S]:suffix.dp[S>>>1];
       // For subsets lacking both endpoints, one of the two proper intervals contains the subset.
       if((S&both)===both&&d!==val)throw Error('cached two-boundary optimum differs');
      }
     }
     directChecked++;
    }
    if(!admissible[backward])continue;
    let dp=null;
    if(keepDP){
     dp=new Uint8Array(1<<h);
     for(let S=0;S<dp.length;S++){
      if((S&both)===both){
       const j=S>>>1&(A.length-1);
       dp[S]=Math.max(A[j]+1-backward,B[j]+backward);
      }else dp[S]=(S&tail)?suffix.dp[S>>>1]:prefix.dp[S];
     }
    }
    result.push({word:w,dp});
   }
  }
 }
 if(result.length!==forwardOnly+2*bothValid||new Set(result.map(x=>x.word)).size!==result.length)
  throw Error('join accounting or duplicate words');
 return {result,candidates,invalid,forwardOnly,bothValid,directChecked};
}


function checkIndependent(h,previous,actual,all=false){
 const previousWords=new Set(previous.map(x=>x.word)), passed=new Set(actual.map(x=>x.word));
 const width=slots(h-1).length, grow=h-2, overlap=slots(h-2).length;
 const poptab=Array.from({length:1<<h},(_,i)=>pop(i));
 const sizes=Array.from({length:1<<h},(_,i)=>poptab[i]),F=(1<<h)-1;
 const k=h>>1, limit=h-k, sub=[],first=[];
 for(let S=1;S<=F;S++){
  if(sizes[S]<=limit)sub.push(S);
  if(sizes[S]===k)first.push(S);
 }
 const dp=new Uint8Array(1<<h);
 function valid(w){
  const x=inMasks(h,w), deg=Array.from(x,y=>h-1-poptab[y]), identity=h*(h-1)/2-pop(w);
  for(const S of sub){
   let best=0;
   for(let X=S;X;X&=X-1){
    const bit=X&-X,v=31-Math.clz32(bit),R=S^bit;
    const m=dp[R]+poptab[x[v]&R];if(m>best)best=m;
   }
   dp[S]=best;
  }
  for(const S of first){
   let d=-k*(k-1)/2;
   for(let T=S;T;T&=T-1)d+=deg[31-Math.clz32(T&-T)];
   if(dp[S]+dp[F^S]+d>identity)return false;
  }
  return true;
 }
 let checked=0,yes=0,rejections=0,outerJoins=0;
 for(const {word} of previous){
  const edgePrefix=dropFirst(h-1,word);
  for(let newCol=0;newCol<1<<grow;newCol++){
   const suf=edgePrefix|((newCol>>>1)<<overlap);
   if(!previousWords.has(suf))continue;
   outerJoins++;
   const attempt=word|(newCol<<width);
   if(!all&&attempt%1013!==0&&attempt!==0)continue;
   const out=valid(attempt);
   if(out!==passed.has(attempt))throw Error('independent split-score disagreement');
   if(out)yes++;else rejections++;
   checked++;
  }
 }
 if(all&&yes!==actual.length)throw Error('independent count mismatch');
 return {checked,yes,rejections,outerJoins};
}
function fingerprint(A){
 let sum=0,h1=0x811c9dc5;
 const words=A.map(v=>v.word).sort((a,b)=>a-b);
 for(const w of words){sum+=w;h1=Math.imul(h1^w,16777619)>>>0;}
 return {sum,rolling32:h1};
}

function key(A){
 function encode(v,p,s){
  return "("+A[v].filter(([w])=>w!==p).map(([w,e])=>(s*e===1?"+":"-")+encode(w,v,s)).sort().join("")+")";
 }
 const n=A.length,d=A.map(e=>e.length),leaf=d.flatMap((x,i)=>x<=1?[i]:[]);
 let remain=n,start=0,end=leaf.length;
 while(remain>2){
  remain-=end-start;
  for(let j=start;j<end;j++){
   const v=leaf[j];
   for(const [u] of A[v])if(--d[u]===1)leaf.push(u);
  }
  start=end;end=leaf.length;
 }
 return leaf.slice(start,end).flatMap(v=>[encode(v,-1,1),encode(v,-1,-1)]).sort()[0];
}
function branch(A,start,parent){
 const ids=[];
 function visit(v,p){
  ids.push(v);
  for(const [w] of A[v])if(w!==p)visit(w,v);
 }
 visit(start,parent);
 const index=new Map(ids.map((v,i)=>[v,i]));
 return ids.map(v=>A[v].filter(([w])=>index.has(w)).map(([w,d])=>[index.get(w),d]));
}
function biArbo(A){
 const n=A.length;
 if(n===1)return 1;
 let best=Infinity;
 for(let r=0;r<n;r++){
  let good=true,leaf=0,both=false;
  const count=(v,p,d)=>{
   if(A[v].length===1)leaf++;
   for(const [w,dir] of A[v])if(w!==p){
    if(dir!==d){good=false;continue;}
    count(w,v,d);
   }
  };
  for(const [w,d] of A[r])count(w,r,d);
  both=A[r].some(e=>e[1]===1)&&A[r].some(e=>e[1]===-1);
  if(good)best=Math.min(best,n+leaf-(both?2:1));
 }
 return best;
}
const memo=new Map();
function seatsRaw(A){
 const n=A.length;
 if(n===1)return 1;
 let best=Math.ceil((42*n-47)/16),leaf=A.filter(e=>e.length===1).length;
 if(A.every(e=>e.length<=2)){
  const anti=A.every(e=>e.length!==2||e[0][1]===e[1][1]);
  return n+Number(anti&&[3,5,7].includes(n));
 }
 if(n>=5&&leaf===3)best=Math.min(best,n+1);
 if(leaf===4||n-leaf===2||n-leaf===1)best=Math.min(best,2*n-2);
 if(n===4&&A.some(e=>e.length===3&&Math.abs(e.reduce((s,[,d])=>s+d,0))===1))best=Math.min(best,5);
 const bi=biArbo(A);
 best=Math.min(best,Math.ceil((9*n-5*leaf-9)/2));
 return Math.min(best,bi,Math.ceil(1.5*(n+leaf)-2));
}
function seats(A){
 const raw=seatsRaw(A);
 if(A.length<4||A.length>11||raw===A.length)return raw;
 const k=key(A);if(memo.has(k))return memo.get(k);
 const z=Math.min(raw,minimumSpine(A,allNeeds(A)).best);
 memo.set(k,z);return z;
}
function branchJobs(A,path,side,need){
 const all=[];
 for(const [i,v] of path.entries())for(const [w,dir] of A[v]){
  if(dir!==side||path.includes(w))continue;
  const d=need[v][w], n=d.n;
  const distance=side===-1?i:path.length-1-i;
  all.push({v,w,n,u:d.u,tail:2*(d.u-n)+distance});
 }
 return all.sort((a,b)=>b.tail-a.tail);
}
function width(jobs){
 let done=0,L=0;
 for(const job of jobs){
  done+=job.n;L=Math.max(L,2*done+job.tail-1);
 }
 return L;
}
function minimumSpine(A,need){
 let best=Infinity, pathBest=null,lr=null;
 function visit(path,v){
  path.push(v);
  const L=width(branchJobs(A,path,-1,need)),R=width(branchJobs(A,path,1,need));
  const bound=path.length+L+R;
  if(bound<best){best=bound;pathBest=path.slice();lr=[L,R];}
  for(const [w,dir] of A[v])if(dir===1)visit(path,w);
  path.pop();
 }
 for(let v=0;v<A.length;v++)visit([],v);
 return {best,path:pathBest,LR:lr};
}
function allNeeds(A){
 return A.map((e,v)=>Object.fromEntries(e.map(([w])=>{
  const B=branch(A,w,v);
  return [w,{n:B.length,u:seats(B)}];
 })));
}
function cores(A,k){
 const seen=new Set();let cur=A.map((_,i)=>1<<i);
 for(let t=1;t<k;t++){
  const nxt=new Set();
  for(const M of cur)for(let i=0;i<A.length;i++)if(M>>i&1)for(const [j] of A[i])if(!(M>>j&1))nxt.add(M|(1<<j));
  cur=[...nxt];
 }
 return cur;
}
function modelWordsSeven(){
 const h=7, A=[], all=[], perms=[], P=[0,1,2,3,4,5,6], F=[];
 function walk(s,p){if(!s.length){perms.push(p);return;}for(const x of s)walk(s.filter(z=>z!==x),[...p,x]);}
 for(let v=0;v<h;v++)for(let w=v+1;w<h;w++)A.push([v,w]);
 const count=(x)=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 walk(P,[]);
 let mandatory=0;
 for(const [i,[v,w]] of A.entries()){if(w===v+1)mandatory|=1<<i;else F.push(i);}
 const inv=perms.map(p=>A.reduce((s,[v,w],i)=>s|(p.indexOf(v)>p.indexOf(w)?1<<i:0),0));
 for(let t=0;t<1<<F.length;t++){
  let D=mandatory;for(const [i,j] of F.entries())if(t>>i&1)D|=1<<j;
  const z=count(D);
  if(inv.some(q=>count(D^q)>z))continue;
  const N=P.map(()=>P.map(()=>0));A.forEach(([v,w],i)=>{N[v][w]=D>>i&1;N[w][v]=1-N[v][w];});all.push(N);
 }
 return {perms,all};
}

function decKey(A,M){
 function E(v,p){return (1+(M>>v&1))+"("+A[v].filter(([w])=>w!==p).map(([w,s])=>(s===1?"+":"-")+E(w,v)).sort().join("")+")";}
 return E(0,-1);
}
function prepareT(A,limit){
 const by=[], inverse=allNeeds(A);
 for(let k=1;k<=limit;k++){
  const seen=new Set();by[k]=[];
  for(const M of cores(A,k)){
   const key=decKey(A,M);if(seen.has(key))continue;seen.add(key);
   const vs=A.flatMap((_,v)=>M>>v&1?[v]:[]),edges=[],jobs=[[],[]];
   for(const [i,v] of vs.entries())for(const [w,s] of A[v]){
    if(M>>w&1){if(s===1)edges.push([i,vs.indexOf(w)]);}
    else{const {n,u}=inverse[v][w];jobs[s===-1?0:1].push({idx:i,n,u,t:2*(u-n)});}
   }
   by[k].push({vs,edges,jobs,mask:M});
  }
 }
 return by;
}
function refinedWidth(jobs,side,pos,D,full=true){
 const h=D.length;
 const J=jobs.map(({idx,n,u,t})=>{
  const a=pos[idx],offset=side===0?a:h-1-a;
  let c=0;
  if(side===0){for(let w=0;w<a;w++)c+=D[w][a];}
  else{for(let w=a+1;w<h;w++)c+=D[a][w];}
  return [t+(full?2*c-offset:offset),n];
 }).sort((a,b)=>b[0]-a[0]);
 let ans=0,run=0;for(const [t,n] of J){run+=n;ans=Math.max(ans,2*run+t-1);}return ans;
}
function verifyActual(a,C,ordered,independent,target=25){
 const {L,h,R,receipts}=C, A=a.A;
 if(L+h+R!==target||L<0||R<0||ordered.A.length!==receipts.length)throw Error('refined certificate size');
 const words=new Set(independent.all.map(S=>S.map(r=>r.join("")).join("")));
 let tested=0;
 for(const [i,D] of ordered.A.entries()){
  if(!words.delete(D.map(r=>r.join("")).join("")))throw Error('model order mismatch');
  const {core,pos}=receipts[i], M=new Map(core.map((v,j)=>[v,pos[j]]));
  if(M.size!==core.length||new Set(pos).size!==core.length||
     pos.some(p=>p<0||p>=h)||core.some(v=>v<0||v>=A.length))throw Error('not injection');
  let internal=0;
  for(const v of core)for(const [w,s] of A[v])if(M.has(w)&&s===1){
   if(!D[M.get(v)][M.get(w)])throw Error('refined core arc');
   internal++;
  }
  if(internal!==core.length-1)throw Error('not a connected subtree');
  let outside=new Set(A.map((_,v)=>v).filter(v=>!M.has(v))), jobs=[[],[]];
  while(outside.size){
   const U=new Set(), S=[outside.values().next().value];
   while(S.length){
    const v=S.pop();if(U.has(v))continue;U.add(v);
    for(const [w] of A[v])if(!M.has(w)&&!U.has(w))S.push(w);
   }
   const values=[...U], hit=[];
   for(const v of values){outside.delete(v);for(const [w,e] of A[v])if(M.has(w))hit.push({w,e});}
   if(hit.length!==1)throw Error('refined component attachment');
   const [{w,e}]=hit,z=M.get(w),n=values.length;
   const u=seats(values.map(v=>A[v].flatMap(([w,s])=>U.has(w)?[[values.indexOf(w),s]]:[])));
   const preceding=e===1;
   const d=preceding?z:h-1-z;
   const known=Array.from({length:d},(_,k)=>preceding?D[k][z]:D[z][z+1+k]).reduce((a,b)=>a+b,0);
   const side=preceding?0:1;
   const width=preceding?L:R;
   jobs[side].push({n,deadline:Math.floor((width+d+1)/2)-known-u+n});
  }
  for(const J of jobs){
   let placed=0;
   for(const {n,deadline} of J.sort((a,b)=>a.deadline-b.deadline)){
    placed+=n;if(placed>deadline)throw Error('refined actual feedback deadline');
   }
  }
  tested++;
 }
 if(words.size)throw Error('missing independently enumerated model');
 return tested;
}
function scout(A,h,patterns,target=31){
 const all=prepareT(A,h).filter(Boolean).flat().filter(K=>K.vs.length<=h)
  .sort((a,b)=>b.vs.length-a.vs.length)
  .map(K=>({...K,rules:Array.from({length:K.vs.length},(_,i)=>K.edges.filter(([a,b])=>Math.max(a,b)===i))}));
 const saved=[], max=target-h, full=(1n<<BigInt(max+1))-1n;
 let live=full,count=0;
 for(const {word} of patterns){
  const X=inMasks(h,word);
  const dl=Array.from(X,(m,i)=>2*pop(m&((1<<i)-1))-i);
  const dr=Array.from(X,(m,i)=>h-1-i-2*pop(m>>>(i+1)));
  let cov=0n;
  function width(jobs,pos,d){
   const J=jobs.map(j=>[j.t+d[pos[j.idx]],j.n]).sort((a,b)=>b[0]-a[0]);
   let r=0,z=0;for(const [t,n] of J){r+=n;z=Math.max(z,2*r+t-1);}return z;
  }
  function take(K,pos){
   const L=width(K.jobs[0],pos,dl),R=width(K.jobs[1],pos,dr);
   if(L+R>max)return false;
   const m=((1n<<BigInt(max-R+1))-(1n<<BigInt(L)))&live;
   if((m&~cov)===0n)return false;
   cov|=m;return true;
  }
  for(const {K,pos} of saved){
   if(K.edges.every(([a,b])=>X[pos[b]]>>pos[a]&1))take(K,pos);
   if(cov===live)break;
  }
  if(cov!==live)for(const K of all){
   const pos=[],k=K.vs.length;
   function visit(i,used){
    if(i===k){if(take(K,pos))saved.push({K,pos:pos.slice()});return;}
    loop:for(let p=0;p<h&&cov!==live;p++){
     if(used>>p&1)continue;
     pos[i]=p;for(const [a,b] of K.rules[i])if(!(X[pos[b]]>>pos[a]&1))continue loop;
     visit(i+1,used|1<<p);
    }
   }
   visit(0,0);
   if(cov===live)break;
  }
  live&=cov;count++;
  if(!live)break;
 }

 let L=null;
 if(live){L=0;while((live>>BigInt(L)&1n)===0n)L++;}
 let checked=0;
 if(live){
  const R=target-h-L, matrices=[], receipts=[];
  for(const {word} of patterns){
   const X=inMasks(h,word);
   const D=Array.from({length:h},(_,u)=>Array.from({length:h},(_,v)=>X[v]>>u&1));
   const hit=saved.find(({K,pos})=>K.edges.every(([a,b])=>D[pos[a]][pos[b]])&&refinedWidth(K.jobs[0],0,pos,D)<=L&&refinedWidth(K.jobs[1],1,pos,D)<=R);
   if(!hit)throw Error("portfolio reconstruction");
   receipts.push({core:hit.K.vs,pos:hit.pos});
   matrices.push(D);
  }
  checked=verifyActual({A},{h,L,R,receipts},{A:matrices},{all:matrices},target);
 }
 return {h,count,live,L,cache:saved.length,checked};
}
function modelSets(last){
 let prior=[{word:0,dp:directDP(2,0)}];
 const all={};
 for(let h=3;h<=last;h++){const current=join(h,prior,h<last).result;checkIndependent(h,prior,current,true);all[h]=current;prior=current;}
 return all;
}
function task(x,models,hs,target){
 for(const h of hs){
  const r=scout(x.A,h,models[h],target);
  if(r.live)return {key:x.key,h,L:r.L,cache:r.cache,checked:r.checked};
 }
 return {key:x.key};
}
return {modelSets,task};})();
const fs=require('fs'), limit=Number(process.argv[3]||6);
const data=fs.readFileSync(process.argv[2]||"RESIDUE.ndjson","utf8").trim();
const X=data?data.split('\n').map(JSON.parse):[], seen=new Set(), finder=adaptive.modelSets(limit);
const H=Array.from({length:limit-2},(_,j)=>3+j), out=[],open=[], hist={};
let weight=0, count=0, comparisons=0;
for(const x of X){
 const n=x.adj.length, W=31;
 if(n!==16||x.out.length!==n||x.weight<1||x.weight>n)throw Error("literal envelope");
 const A=x.adj.map((m,u)=>Array.from({length:n},(_,v)=>v)
  .filter(v=>(m>>v&1)!==0).map(v=>[v,x.out[u]>>v&1?1:-1]));
 if(A.some((J,u)=>J.some(([v,d])=>!A[v].some(([w,e])=>w===u&&e===-d))))throw Error("orientation symmetry");
 if(A.filter(J=>J.length===1).length!==x.leaves)throw Error("leaf count");
 function code(v,p,flip){
  return "("+A[v].filter(([w])=>w!==p).map(([w,d])=>((d===1)!==flip?"+":"-")+code(w,v,flip)).sort().join("")+")";
 }
 const K=A.flatMap((_,v)=>[code(v,-1,false),code(v,-1,true)]).sort()[0];
 if(x.weight!==1||seen.has(K))throw Error("independent literal canonical reversal disagreement");
 seen.add(K);
 const r=adaptive.task({A,key:x.key},finder,H,W);weight+=x.weight;
 if(!r.h){open.push(x);continue;}
 out.push({weight:x.weight,...r,R:W-r.h-r.L});
 hist[r.h]=(hist[r.h]||0)+x.weight;
 count+=x.weight;comparisons+=r.checked;
}
console.log(JSON.stringify({strictResidue:weight,groupResidue:X.length,adaptiveRooted:count,
 adaptiveGroups:out.length,comparisons,hist,certs:out,unresolved:open.reduce((a,b)=>a+b.weight,0),open},null,2));
#!/bin/sh
set -eu
i=$1
b=$(printf 'shards/shard-%02d' "$i")
./scan16-csp "$b.ndjson" "$i" 32 >"$b.scan.log" 2>"$b.scan.progress"
node --max-old-space-size=850 adaptive16-robust.js "$b.ndjson" 6 >"$b.host31.json"
python3 -B - "$b" <<'PY'
import sys,json
b=sys.argv[1];x=json.load(open(b+'.host31.json'))
keys=('strictResidue','groupResidue','adaptiveRooted','adaptiveGroups','comparisons','hist','unresolved')
assert x['strictResidue']==x['groupResidue']==len(x['certs'])+len(x['open'])
assert x['adaptiveRooted']==x['adaptiveGroups']==len(x['certs'])
with open(b+'.summary.json','w') as f:json.dump({k:x[k] for k in keys},f,sort_keys=True)
with open(b+'.open.ndjson','w') as f:
 for e in x['open']:f.write(json.dumps(e,separators=(',',':'))+'\n')
PY
sha256sum "$b.ndjson" "$b.scan.log" "$b.host31.json" "$b.summary.json" "$b.open.ndjson" >"$b.sha256"
#!/bin/sh
set -eu
cat shards/shard-??.open.ndjson >WIDE7.ndjson
node --max-old-space-size=850 adaptive16-robust.js WIDE7.ndjson 7 >WIDE7.json
python3 -B - <<'PY'
import json
x=json.load(open('WIDE7.json'))
with open('WIDE8.ndjson','w') as w:
 for e in x['open']:w.write(json.dumps(e,separators=(',',':'))+'\n')
PY
node --max-old-space-size=850 adaptive16-robust.js WIDE8.ndjson 8 >WIDE8.json
python3 -B - <<'PY'
import json
x=json.load(open('WIDE8.json'))
with open('FINAL-OPEN.ndjson','w') as w:
 for e in x['open']:w.write(json.dumps(e,separators=(',',':'))+'\n')
PY
g++ -O3 -std=c++20 median-count.cpp -o median-count
./median-count 8 >MEDIAN-COUNTS.log
sha256sum WIDE7.ndjson WIDE7.json WIDE8.ndjson WIDE8.json FINAL-OPEN.ndjson MEDIAN-COUNTS.log >WIDE.sha256
// Independently enumerate median tournament words using internal interval optimality.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <unordered_set>
#include <vector>
int ix(int h,int i,int j){return i*(2*h-1-i)/2+j-i-1;}
int main(int argc,char**argv){
  int n=argc>1?std::stoi(argv[1]):7;assert(n>=2&&n<=8);
  std::vector<int> prev{1};
  std::cout<<2<<' '<<1<<'\n';
  for(int h=3;h<=n;h++){
    std::unordered_set<int> wanted(prev.begin(),prev.end());
    std::vector<int> result;
    for(int prefix:prev){
      int D=1<<ix(h,h-2,h-1);
      for(int i=0;i<h-1;i++)for(int j=i+1;j<h-1;j++)
        D|=((prefix>>ix(h-1,i,j))&1)<<ix(h,i,j);
      for(int x=0;x<(1<<(h-2));x++){
        int Y=D;
        for(int i=0;i<h-2;i++)Y|=((x>>i)&1)<<ix(h,i,h-1);
        int suffix=0;
        for(int i=1;i<h;i++)for(int j=i+1;j<h;j++)
          suffix|=((Y>>ix(h,i,j))&1)<<ix(h-1,i-1,j-1);
        if(!wanted.contains(suffix))continue;
        std::array<int,8> out{};
        for(int i=0;i<h;i++)for(int j=i+1;j<h;j++){
          if(Y>>ix(h,i,j)&1)out[i]|=1<<j;else out[j]|=1<<i;
        }
        std::array<int,256> dp{};
        for(int S=1;S<(1<<h);S++)
          for(int R=S;R;R&=R-1){
            int v=std::countr_zero(unsigned(R));
            dp[S]=std::max(dp[S],dp[S^(1<<v)]+std::popcount(unsigned(out[v]&S)));
          }
        if(dp[(1<<h)-1]==std::popcount(unsigned(Y)))result.push_back(Y);
      }
    }
    assert(result.size()==std::unordered_set<int>(result.begin(),result.end()).size());
    std::cout<<h<<' '<<result.size()<<'\n';
    prev=std::move(result);
  }
}
"""Independent census, shard coverage, signature and host-width checks."""
from collections import Counter
from itertools import combinations, permutations
from functools import cache
from math import comb
from fractions import Fraction
import hashlib,json,sys,re,pathlib

def species(N, signs):
    A=[Counter() for _ in range(N+1)]
    V=[Counter() for _ in range(N+1)]
    A[1][1]=V[1][1]=1
    for n in range(2,N+1):
        prev={(0,0,0):1}
        for b in range(1,n):
            for L,c in sorted(A[b].items()):
                Q=dict(prev)
                for (w,l,k),m in prev.items():
                    for j in range(1,(n-w-1)//b+1):
                        z=(w+j*b,l+j*L,min(2,k+j))
                        Q[z]=Q.get(z,0)+m*comb(signs*c+j-1,j)
                prev=Q
        for (w,l,k),c in prev.items():
            if w==n-1:
                A[n][l]+=c;V[n][l+(k==1)]+=c
    return A,V

def census(N=16):
    A,V=species(N,1); S,T=species(N,2)
    abs_count=Counter(T[N]); top_count=Counter(V[N]); fixed=Counter()
    # Directed mark distinguishes which endpoint of the marked edge comes first.
    P=Counter()
    for a in range(1,N):
        for l,x in A[a].items():
            for k,y in A[N-a].items():P[l+k]+=x*y
    E=Counter()
    bins=[(a,l,x) for a in range(1,N) for l,x in A[a].items()]
    for i,(a,l,x) in enumerate(bins):
        for j in range(i,len(bins)):
            b,k,y=bins[j]
            if a+b==N:E[l+k]+=comb(x+1,2) if i==j else x*y
    top_count.update(E);top_count.subtract(P)
    # Oriented edges already carry an ordered pair, and a directed mark doubles it.
    for a in range(1,N):
        for l,x in S[a].items():
            for k,y in S[N-a].items():abs_count[l+k]-=x*y
    assert N%2==0
    for l,x in S[N//2].items():fixed[2*l]=x
    assert all(abs_count[l]>0 and (abs_count[l]+fixed[l])%2==0 for l in range(2,N))
    rev={l:(x+fixed[l])//2 for l,x in abs_count.items() if x}
    return top_count,abs_count,fixed,rev

@cache
def models(h):
    es=[(i,j) for i in range(h) for j in range(i+2,h)]
    ps=[[tuple(sorted(q)) for q in combinations(p,2) if q[0]>q[1]]
        for p in permutations(range(h))]
    score=[]
    eidx={pair:i for i,pair in enumerate(es)}
    for p in ps:
        # A backwards order pair reverses the contribution of its arc.
        score.append((len(p),sum(1<<eidx[q] for q in p if q in eidx)))
    return sum(all(2*(x&mask).bit_count()<=d for d,mask in score) for x in range(1<<len(es)))

def bits(a):
    while a:
        l=a&-a;a^=l;yield l.bit_length()-1

def treeword(x):
    A=x['adj'];O=x['out'];N=len(A)
    assert N==len(O)==16 and x['weight']==1
    assert sum(a.bit_count() for a in A)==30
    assert x['leaves']==sum(a.bit_count()==1 for a in A) and 7<=x['leaves']<=13
    for v,(a,o) in enumerate(zip(A,O)):
        assert 0<a<1<<N and 0<=o<1<<N and o&~a==0 and not (a>>v&1)
        for w in bits(a):
            assert A[w]>>v&1 and (o>>w&1)+(O[w]>>v&1)==1
    base=[tuple(bits(a)) for a in A]
    def far(v):
        q=[v];par={v:-1}
        for u in q:
            for w in base[u]:
                if w not in par:par[w]=u;q.append(w)
        assert len(q)==N
        return q[-1],par
    endpoint,_=far(0);v,par=far(endpoint)
    path=[v]
    while par[v]>=0:v=par[v];path.append(v)
    centers={path[len(path)//2],path[(len(path)-1)//2]}
    def sig(v,p,flip):
        return b'('+b''.join(sorted((b'+' if bool(O[v]>>w&1)!=flip else b'-')+sig(w,v,flip)
                             for w in base[v] if w!=p))+b')'
    return min(sig(c,-1,f) for c in centers for f in (0,1))

def audit(d):
    d=pathlib.Path(d); shells=Counter(); cand=Counter(); stage=Counter(); roster=Counter()
    seen=set(); ks=set(); hist=Counter(); checks=0; unresolved=0; allOpen=[]
    for s in range(32):
        p=d/'shards'/f'shard-{s:02d}'
        def file(ext):return pathlib.Path(str(p)+'.'+ext)
        for line in file('sha256').read_text().splitlines():
            want,name=line.split('  ')
            got=hashlib.sha256((d/name).read_bytes()).hexdigest()
            assert want==got
        top, *rest=file('scan.log').read_text().splitlines()
        m=re.fullmatch(r'shard (\d+)/32 scanned (\d+) universe (\d+) total (\d+) misses (\d+)',top)
        i,S,U,C,R=map(int,m.groups());assert i==s and U==15434 and S==len(range(s,U,32))
        shells['window']+=S
        js=[list(map(int,L.split())) for L in rest]
        assert [j[0] for j in js]==list(range(7,14)) and sum(sum(j[1:]) for j in js)==C
        assert sum(j[-1] for j in js)==R
        for l,*v in js:
            cand[l]+=sum(v);roster[l]+=v[-1]
            for k,c in enumerate(v):stage[k]+=c
        x=json.loads(file('host31.json').read_text())
        pools={z['key']:z for z in x['certs']};opl={z['key']:z for z in x['open']}
        assert len(pools)==len(x['certs'])==x['adaptiveGroups']==x['adaptiveRooted']
        assert len(opl)==len(x['open'])==x['unresolved'] and not (pools.keys()&opl.keys())
        assert x['strictResidue']==x['groupResidue']==R==len(pools)+len(opl)
        hrow=Counter();cLocal=0
        for zz in file('ndjson').open():
            e=json.loads(zz); w=treeword(e);k=e['key']
            assert w not in seen and k not in ks;seen.add(w);ks.add(k)
            if k in pools:
                z=pools.pop(k);h=z['h'];assert 3<=h<=6
                assert z['L']+h+z['R']==31 and min(z['L'],z['R'])>=0 and z['weight']==1
                assert z['checked']==models(h) and z['cache']>=1
                hrow[h]+=1;cLocal+=z['checked']
            else:assert e==opl.pop(k)
        assert not pools and not opl
        assert dict(hrow)=={int(k):v for k,v in x['hist'].items()} and cLocal==x['comparisons']
        hist.update(hrow);checks+=cLocal;unresolved+=x['unresolved']
        assert [json.loads(y) for y in file('open.ndjson').open()]==x['open']; allOpen.extend(x['open'])
    print('topologies',shells['window'],'csp residual candidates',sum(cand.values()),'direct stages',sorted(stage.items()))
    print('literal fallbacks by leaf',sorted(roster.items()),'unique independent keys',len(ks))
    print('first adaptive width hist',sorted(hist.items()),'model checks',checks,'remaining',unresolved)
    medium={int(h):int(v) for h,v in (line.split() for line in (d/'MEDIAN-COUNTS.log').open())}
    assert all(medium[h]==models(h) for h in range(3,7))
    for line in (d/'WIDE.sha256').open():
        want,name=line.rstrip().split('  ');assert hashlib.sha256((d/name).read_bytes()).hexdigest()==want
    rem=allOpen
    assert len(rem)==unresolved
    for h in (7,8):
        q=f'WIDE{h}'; assert [json.loads(zz) for zz in (d/(q+'.ndjson')).open()]==rem
        x=json.load((d/(q+'.json')).open()); c=x['certs']; new=x['open']; keys=lambda C:{z['key'] for z in C}
        assert x['strictResidue']==x['groupResidue']==len(rem)==len(keys(rem))
        assert keys(c).isdisjoint(keys(new)) and keys(c)|keys(new)==keys(rem)
        assert all(z['h']==h and z['L']+h+z['R']==31 and min(z['L'],z['R'])>=0 and z['weight']==1
                   and z['checked']==medium[h] and z['cache']>=1 for z in c)
        assert x['adaptiveRooted']==x['adaptiveGroups']==len(c)==len(keys(c))
        assert x['unresolved']==len(new)==len(keys(new)) and x['comparisons']==len(c)*medium[h]
        assert x['hist']==({str(h):len(c)} if c else {})
        old={zz['key']:zz for zz in rem}; assert all(old[zz['key']]==zz for zz in new)
        hist[h]+=len(c);checks+=x['comparisons'];rem=new
        print('wide',h,'certified',len(c),'remaining',len(new))
    assert [json.loads(zz) for zz in (d/'FINAL-OPEN.ndjson').open()]==rem
    print('adaptive total hist',sorted(hist.items()),'model checks',checks,'final unresolved',len(rem))
    print('independent median model counts',sorted(medium.items()))
    print('Exact host31 pass' if not rem else 'Genuine unproved cases remain')

if __name__=='__main__':
    T,A,F,R=census()
    assert sum(T.values())==19320
    assert sum(T[l] for l in range(7,14))==15434
    assert sum(R.values())==120441076
    assert sum(R[l] for l in range(7,14))==80173179
    print('independent unsigned and oriented leaf tables',sorted(T.items()),sorted(R.items()))
    if len(sys.argv)>1:audit(sys.argv[1])
#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD
sha256sum -c SOURCE.sha256
D=$(mktemp -d "${TMPDIR:-/tmp}/order16-host31.XXXXXXXX")
trap 'rm -rf "$D"' EXIT HUP INT TERM
cd "$D"
cp "$src"/census16.js "$src"/scan16-robust.cpp "$src"/scan16-csp.cpp "$src"/adaptive16-robust.js "$src"/run-shard.sh "$src"/wide.sh "$src"/median-count.cpp "$src"/audit16.py .
node census16.js >CENSUS.log
cmp "$src/CENSUS.log" CENSUS.log
g++ -O3 -std=c++20 scan16-csp.cpp -o scan16-csp
g++ -O3 -std=c++20 scan16-robust.cpp -o scan16-robust
for s in 0 11 23; do
    ./scan16-csp "sample-csp-$s.ndjson" "$s" 32 120 >"sample-csp-$s.scan.log" 2>"sample-csp-$s.progress"
    ./scan16-robust "sample-plain-$s.ndjson" "$s" 32 120 >"sample-plain-$s.scan.log" 2>"sample-plain-$s.progress"
done
python3 -B - <<'PY'
import json
def ids(f):
    L=sorted((o["key"],o["leaves"]) for o in map(json.loads,open(f)))
    assert len(set(L))==len(L)
    return L
for s in (0,11,23):
    a=ids(f"sample-csp-{s}.ndjson"); b=ids(f"sample-plain-{s}.ndjson")
    assert a==b
    print("CSP vs unpruned exact residual comparison",s,len(a))
PY
mkdir shards
case ${JOBS:-4} in 1|2|3|4|5|6) jobs=${JOBS:-4} ;; *) echo 'JOBS must be 1–6' >&2;exit 1;; esac
seq 0 31 | xargs -P "$jobs" -n1 ./run-shard.sh
./wide.sh
sha256sum -c "$src/OUTPUT.sha256"
python3 -B audit16.py . >AUDIT.log
cmp AUDIT.log "$src/AUDIT.log"
cat AUDIT.log
953fd552d47af582d4a9ef87179f9ecd7ae9795772b47a9f63deab99a443bb92  shards/shard-00.ndjson
50d36be91de0ba48cdc13feb2a260e0bcaf4d503eea630fe5357381ea82be0a7  shards/shard-00.scan.log
539c45676d7cc412ebdc1dae64e4b97fe231d04439c3bc39f448f6561838f36b  shards/shard-00.host31.json
265918a07dc4299f0789c1f929bca5bf04d9bac99c69eec357819123e3941bb4  shards/shard-00.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-00.open.ndjson
8f3728a8499eb50e6ddc00e5ad909d82bf978c58906aba4615af8954bd27f569  shards/shard-01.ndjson
5dc01d7926fcb9361740b0b70b7405c7816688ae456748c54954455e5186237f  shards/shard-01.scan.log
505d963314dbb5d353f6c7d7c1e6105b5917958f105cfec9b762fd7c630d2a3d  shards/shard-01.host31.json
8ec0a8e9ebba707ece79822649ee07d6de5cba9a0d751304e349ac6c17fa437d  shards/shard-01.summary.json
d39bf5fe8d3c06206ccbe57c61513fb21b9be670b62d404c733447bd1ec057be  shards/shard-01.open.ndjson
7043f5f82ac0065598ae9376f82daff940cfeb9a20de0acf0b5b5714a525669c  shards/shard-02.ndjson
6b4de1a6bad1356012c82db70cdb0f3322b7aca3e6ed3b1af193170e5a0fc3e0  shards/shard-02.scan.log
668efb5ae7a5bfd1ae05ea9d70c9cb83fa34ff06ba42b9c092a45bc3773e0935  shards/shard-02.host31.json
31a6429a0094dd1a4e6b210a2b6a814be9f3b8a0a36f52baf80761fb21a9871e  shards/shard-02.summary.json
6875b64a16d97c9f6c59f337bf4e36877099c377acdc61caebe12cbd6ee291cb  shards/shard-02.open.ndjson
cdc074454c3442852e4dbf23530756237efba5e2497cf842dd98b9ff2b6916cc  shards/shard-03.ndjson
57a85c019afe4189a4c85a49fcdeb342ac69c89ac93da3ee6dff0ad7d0d1c2c9  shards/shard-03.scan.log
d7a9dd913b833bd1aa1af90ff9fcb69cbb6593ee47f52a621a01ca79ffad42c8  shards/shard-03.host31.json
6d909b62f52d401c064a57a383c7737217e51252b8f32c1d01a6d4d57d2103f1  shards/shard-03.summary.json
3ee037908fa836971ab5281ba28717f0f0eeca21f7a0affd05c2bab82e6118f5  shards/shard-03.open.ndjson
0051791d2a6208105bc0dc6b64a7027b303e7f6ef7e68fc27535d2959aca5212  shards/shard-04.ndjson
57ac76711b228637e31e41993ab90b1585a23181dba7736dd34f77fceeae1ee1  shards/shard-04.scan.log
2f438ccb0a1a11609ce9b11aad5158646fe915e718d027f833779301b4d0048b  shards/shard-04.host31.json
ff22a80bdd50fe634f75441d18bde33b78e9f48b22bf8caf617dbe6dfb609b12  shards/shard-04.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-04.open.ndjson
5ff76eba0936e10fcf92091453f32ae366ff34281fd244024ed82fa57df2e67e  shards/shard-05.ndjson
33338b2b375bfa0590da8be8924eadcb1397ffa9212decf51adab183620dd2dd  shards/shard-05.scan.log
914695b01edfbbffc99b580552399cface413ac7590dc87103e4a53198511a21  shards/shard-05.host31.json
d478a99c0170faaf2c115415eb5c4af8d58f5d9d2c6ab92f8c655699b87eaa76  shards/shard-05.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-05.open.ndjson
c5646a2faea0670acbc39d92c011fb810b218d7a04cd72e25a49dd140de54865  shards/shard-06.ndjson
fa81c644c8808ee2275eb4831828122f9f3d451731454b1474b227b434772d1e  shards/shard-06.scan.log
8994ad0dbd1f8075634b44597d63e5e04a6c3e91a087fa4b2a5904a33ebeac75  shards/shard-06.host31.json
2e610bd2b961fbd10ed90039ede84e3f62f91289757faf8987293bcbcd26d895  shards/shard-06.summary.json
76a9fa613230ee684aa11e8f7313fbccf770da41c3826fa5ff23a6af72061ecf  shards/shard-06.open.ndjson
7dab2d6a4616df86856a41e63c4ec5cd4907159c0897d88e4708508a13b1450f  shards/shard-07.ndjson
7a521a036a365e88cc5bef49c26c3e36b7c053b353531d41fb8c80b25758d802  shards/shard-07.scan.log
69448bf40f19ab760668e40abc4654b2400afaccf002692f29a73ebecbcb9b20  shards/shard-07.host31.json
c4ed282bc405f2495d6fc633088d20ae578dbbd732b1890dd78205f923bf2feb  shards/shard-07.summary.json
4404cc7d988d2d9a72a11cf6d99417f0ff711aa6015061b7db398fc23e0bf855  shards/shard-07.open.ndjson
c671b1e5e5b2c9464927d989bf73659005f901b0cb43658ef0367e1643515906  shards/shard-08.ndjson
b99b290f2db35d228596a244926322b9023a0b2391e833275ef6538f60419aab  shards/shard-08.scan.log
078acb282a888350c258ffbc4d0bfd18a1bbc2cc6d45b07acce9cceae8bc07d1  shards/shard-08.host31.json
14924e7f3c1e3fecbbfb6a194c3fefbd88a12cbe14f04e5d3540a08c3c5a30f9  shards/shard-08.summary.json
2286ad21c63df75e834dd568faf15266cabd4e27dfc1947c966d69543f7a117f  shards/shard-08.open.ndjson
3c723167e26e05584694df669c605b86fa47a1dbbf9b1713b7290a95927daaf0  shards/shard-09.ndjson
d3af50595b2012951d1d542933eb4160bdde672d2138777a98e112f05e4d3cd0  shards/shard-09.scan.log
a2e6eaa9e7c697a9f223da25caa58540482522b31a506f51c36aa9848a20b844  shards/shard-09.host31.json
b712b30a17cf109fb3a372a3cd4573f05e58a4f5b686d73063c85ab38e09669e  shards/shard-09.summary.json
4a328873d1caf3f0efba9307825d06f3e6e805099b2c09ff489fe5c8fef31259  shards/shard-09.open.ndjson
5ef99b836985ba3eaefde263910f5ef93e86f697c19812673c935e5e23c58665  shards/shard-10.ndjson
c260a54eeaec087da4b0e6c13925637b5267982aacfc5d69cad45f991fba54e9  shards/shard-10.scan.log
454df4e8a6b00ca08b61587ca51cadd2e75a17658e7f829e87270aeaa17c76e2  shards/shard-10.host31.json
0d5c15fbe079b3160b628536040ad3884d7f1c047ef690b0997d3e26089d8c5b  shards/shard-10.summary.json
6c32a2f5e15e580a6638c1b6bbabfa0ed22e64d706456b60a5c9922ceb296fad  shards/shard-10.open.ndjson
345d5639469d3de2d980501253d00a49e8feb4ee210c5f50b51de382c6c6322f  shards/shard-11.ndjson
74cf0d3d710164aaa1f83117c873d5bbc5072383717e45d705638d1d7be5e5b0  shards/shard-11.scan.log
c97c7bad54b69463f3a3c7d38986619f5460784f08057bcf0c9284a1a5e48405  shards/shard-11.host31.json
8f83695e43c466d553ee88b1f47b6fb5efb768801e89c6a9d7b39eb70d3d1bb0  shards/shard-11.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-11.open.ndjson
d51392787315418c931542522d41cdeb3f6cf834fb9e2c05b4bb37494b3fa5c2  shards/shard-12.ndjson
25fdc59b7fee5a39c3cb5abb7c4e632c68f92a06f2e8ff5da2c71fbcd6da2337  shards/shard-12.scan.log
20b2c699590f38669592456bdc9cd49939cbae896861fe870bf1b932d63089c5  shards/shard-12.host31.json
5a08aad5d4fab9a41ee9cabe8ddf7dfa1177bbd8e197d78c3bea4b58764eb65a  shards/shard-12.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-12.open.ndjson
5c993fe05e138d1f7e1871d891e7a856a749bd7764e5fa65af8df07b3ea61a6e  shards/shard-13.ndjson
eab3be8364cb45b546a8dc7f146acd6063c6216dff8fd75d562fa78fd929c549  shards/shard-13.scan.log
5af554905c292494aaf80a1e8974a4d42b74c61cf9641e8329af1c9b0335f63e  shards/shard-13.host31.json
e362acb266974fb97e18f6f7a047bcd0b84e4086f23a18f541c5e1a603f487b3  shards/shard-13.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-13.open.ndjson
1cdc41ab3f914f5299af44984b39908c714683bd11b6b57e9da7a666496b57a9  shards/shard-14.ndjson
d2e7048b0c18bbf97cf1c164aa0096d6cede85e03d0fa8d7cbd3ddfeb222d1d1  shards/shard-14.scan.log
608077b676e94ad773d9f68bddab278556589eafacc8f0dbb456049e32a031ab  shards/shard-14.host31.json
abcf715b964e59e119b94ffd35ad30ae36ff1e6dad9a7778a588dee85f234e49  shards/shard-14.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-14.open.ndjson
5fd4432ac1593a0b275c21b1052d605ac42c563425fb4b0786d078b1bcd528e6  shards/shard-15.ndjson
914e10016a3e7b959f84fe3c21b37829a82c4522ce9aa086215c7faed6138143  shards/shard-15.scan.log
8cbdcfa467343143a84a72ede89b3c9f7614cb26ee78c50bbe7516fc94faecec  shards/shard-15.host31.json
815a9b4517183bc87ba0a698e2b22a0948a5d0882bb296c1cfc6796b43180964  shards/shard-15.summary.json
993e14a42417612a56789b011cbc79685519ff1bbe9d47d96252cc4ef5036741  shards/shard-15.open.ndjson
958c29eea36fbbdbe399c74b29cdc2475c0f628aa69c364dbb24343dec941fd3  shards/shard-16.ndjson
98d6e1bd9befe81e815e2a8a52e3250ff7d4b1d3a7d7c49e86f633b613995f42  shards/shard-16.scan.log
eda8f73703f86c62b6ed2db93cc08d4804a05cd128b2d8b7d93d47f2a31c4c5e  shards/shard-16.host31.json
d36b6d9ff58f5f3538bcd5822253d8f2dc391c281e78b0d5008860452dc7d905  shards/shard-16.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-16.open.ndjson
ebc960da0060476f15b6b51bddc494770f73183fedcba49ff83ac4c39efef29f  shards/shard-17.ndjson
5c4256faec8e67755e1065e8b3a4d6b56b4dc55c6d4cba48422fc33c0664c6c2  shards/shard-17.scan.log
3ef49a11a1473464f8a25572d2be7296ee1792f025ee041da308957cbec24296  shards/shard-17.host31.json
3d2693dc9a9b47e70a6c46b094ebe5b6eee2322b94bc32e2ce8f982279eb495a  shards/shard-17.summary.json
93bfa1063266e8c2b8c930ce17f67b9be7e03a9f722a4601d6a81311f767302a  shards/shard-17.open.ndjson
f63eb371eb731a80fe6c0cb9cf5ec4f9f4bdd53958204638038d82bd02b4e35c  shards/shard-18.ndjson
354b3ee4a21b9c78a5b6f4434b63ef5cc556dceb7e6ce28c2f30931a246ad4ad  shards/shard-18.scan.log
5917cc942965c20c941c333242b5702015036c631d066015497700cd572c37f7  shards/shard-18.host31.json
03ab40ac139bc0dc41601f9e9f7f8949bd57fc1d912ff55df18775193954f9aa  shards/shard-18.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-18.open.ndjson
e5af295080f7e00114d7f7a4c5baee6a3b98610d9657f6461d0583caf9d64463  shards/shard-19.ndjson
9ccd26252be881d4a1e7c08d4dce156e8b43599363ed9ffd62f32adaa7b16088  shards/shard-19.scan.log
f134a79776be138f626552dff4455afe6eebd72ffcb0851c5e88ac3c2bee33dd  shards/shard-19.host31.json
224728d4eed0f8fb4186efc52d39cbd3aa925a89128a81232b3a5b25a8fca778  shards/shard-19.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-19.open.ndjson
db42d111c45b8812329286a5ee79e09c852f4326a326699b61a55b9607fdcf1c  shards/shard-20.ndjson
766b0c1b98c19b2c47e3728e3231b1921a39111c28a08e2306df74fbe78fc6c3  shards/shard-20.scan.log
d2a7b7eb6147fcf652f32e804486e76b97aef59857ebc983cac70f378c3e55bb  shards/shard-20.host31.json
859419cb8afef785f9c327a1359abe5130e2bd4dcdb68be847e882cd61643a70  shards/shard-20.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-20.open.ndjson
d3d0cda612cd8bcc439df7d0bfc239ce736f6bd24d368e2b7098398f77510b7c  shards/shard-21.ndjson
4d7f945038bc49943c42d67ca1c316ef2535c8c77f36481557db8d86b2cfebfe  shards/shard-21.scan.log
9cb63a202c1685b1c558cdeaaff6ce09bd5a85fa4809a56c9405ec50c65d3628  shards/shard-21.host31.json
d924329aa033e5d57b4a758211d63c207eb264bcdf75ad87a0ee9acc33daf648  shards/shard-21.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-21.open.ndjson
2144b87c8bdfa6c92b3a8149fe0198c46d6c8dfd02c660ee156675a1fcd9d54b  shards/shard-22.ndjson
935a2ee97608eccfc33004b00b981c1550cbda29e823bbea9bae506e90698852  shards/shard-22.scan.log
eee7b18c6d9e0d211c6de0fee9cbaabff9dba0db77277d0578010f4caff3b1f2  shards/shard-22.host31.json
f7cd7703c728b3eaf8572938d90a1a6f171b7e36cd9b5237eaff58cd1e4487fb  shards/shard-22.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-22.open.ndjson
07d36d0248306654f0000e7de79c6afbc90402798e48dce33124c5c8ef450778  shards/shard-23.ndjson
a811201a004bdae453fb8fb2f127e9d3a4a29837679b75307bd8acb21e723b78  shards/shard-23.scan.log
b9718a54c82052d3762d338a4809c3d8bc8b126550a825da05d28ece2435666f  shards/shard-23.host31.json
5cb946c13ac2f5e55da638d1fb78c3ff037b534f9310fb647a8629b9aed53d3c  shards/shard-23.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-23.open.ndjson
6c5c0134861b5fd4d5cc7b4c9d4093f7f8b6fe50d1bfd679e72f0a25d8e793e9  shards/shard-24.ndjson
36fb27d965fd7dd17b6eb9ea74fef4737f4dda73f683e678956e976814dd1d7c  shards/shard-24.scan.log
06783194ea020d467b76d2b78ff068b05e29af58c4b89d658cb39036dc0c1d36  shards/shard-24.host31.json
c6f47034c876f420f91de80e07faeae430ec125e44b5bfca7cba8ce175bf3204  shards/shard-24.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-24.open.ndjson
3b3f4105a9879f339eef72f10b443fdf6385155280ff4a1b3902e8b91622ed3d  shards/shard-25.ndjson
b67b337babf19f7e9b51d1a6c784e12931bf131f6f5387898b7036fec49ce9c3  shards/shard-25.scan.log
cbe6c9c7b8d01ea43336cfff9ffb85186a281eea2becf5df8ad23bbee37e52cf  shards/shard-25.host31.json
1210814f9697f30032e1a567934e4b5b8300e5882d61be564e06d40e3c332a5e  shards/shard-25.summary.json
6a362ce38a567ded62b9b0be7083686073e9b423c96423b002520c45e549a190  shards/shard-25.open.ndjson
a9988f32e25bc7464092cbeb6e0f004e6a87e89e6d05e89051fd0ee083ddaa94  shards/shard-26.ndjson
eb633854a7d2c5913899f58b3d8df152da4ef74a232d719b7680611586bd3cbb  shards/shard-26.scan.log
818177483e2213a74afef939cd160915844f061c076058ef2eb803f88340e5d7  shards/shard-26.host31.json
5c2cf0da7a75cb4df38db0b91a3ff587bf9b8068d78ea64f2dd27e33e1aac196  shards/shard-26.summary.json
4593c467e5f0f26451c21f4de197c4c40349676272e7fb7d1bdc6ec022e060f4  shards/shard-26.open.ndjson
85f2bb70e870a7e29220afb7a20b7fba83a5d546539d070012afe0a3860b7ca3  shards/shard-27.ndjson
2be081c72717855c41dd8fb117e95d55ef9f22b00ecf47601c9cec0bb4dd5795  shards/shard-27.scan.log
17db6f03130e6ee9dcfad7cf350aba771478c2c489abd693620a0ce07b71921e  shards/shard-27.host31.json
d3a57d45e3ccec1b343acd91b057b32e23fa51daca3f9b3bc5c5621a1c4d852b  shards/shard-27.summary.json
29adeb884728cc39567761cd21b7de921efb28dfba535d5eef1de95cc0cd5be0  shards/shard-27.open.ndjson
8a4a6577b84969bae86f116147e6a84034f2c8b92cc4e6740212dc9d88bf22be  shards/shard-28.ndjson
17de04ca3171b9553df07f10c23b7055edb9d985b2b9c67394618541b54d2ca4  shards/shard-28.scan.log
10f1c89af8df3cdfba59450aaa155f19a4e643e49566a8aac3f522a6309af4eb  shards/shard-28.host31.json
ceb23a46a5d0bfd344b68658f0fa6dfe824f99ecb1439da8705787678e85cced  shards/shard-28.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-28.open.ndjson
37e63e2c044fc5969102da08478b2d5b5dcd9a7b5c62bdb658e71954f408a300  shards/shard-29.ndjson
8d0213040622a7683c216be3c6e3c8e653bfbdd3d2e522029f5e94eaca3eb6ff  shards/shard-29.scan.log
bc9e2aa8d4374b9ff3c0535e046c10868c84fb7d1fe992b6bf64255d89abb2a7  shards/shard-29.host31.json
cdd34ec8d2318f88dc19e945d5a839458ac0fd0c7f26aa2c3130cdd714d587e1  shards/shard-29.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-29.open.ndjson
1d82a85aeead035bafdcee8caaabe4430fea84236988906e5f04240f753bf395  shards/shard-30.ndjson
e392b51b00f60cf53b7cc6099018bff5b1b8639574d5cba2a9a0b8ab8ff20ebb  shards/shard-30.scan.log
c8ea816419ff579a373bde4049fe1b4c543b6db8d70a04104316b8da0f58343c  shards/shard-30.host31.json
b1f323a7aa262c643f11d438916280da2d9fa9d1c0c5afee145e319216be72a2  shards/shard-30.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-30.open.ndjson
28d0e8e1266e1cdf4761b69ee428e40a9dc5a94c9d79a6cb7f65d3b8d503e061  shards/shard-31.ndjson
603d6d1acf1fc5ac08b1c5d973c607ecc0a341a3aad4158e59f2276325330b45  shards/shard-31.scan.log
3ae938ffa091e3a282eb98512b0aa4d7cb77c17668ee641d9e6979bc6d6ccdb3  shards/shard-31.host31.json
753e8124c0a16de5e89593bd8613a98374516eb9d74bedc2656a9a476a522d5f  shards/shard-31.summary.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  shards/shard-31.open.ndjson
9429369992be9f151bc3177d5d12d093278afe4e5c65d588e036c27f3b106f07  WIDE7.ndjson
53562703a69092004c44e887d26694e80d55a0514597fe3ecf77f4b8fcfcfced  WIDE7.json
d5179e7453231cd2971d97857d3e8e721ccb9080be18f9076bac2f315cc806fc  WIDE8.ndjson
1302384fceceb9f734ec4ad17d78afa3ccf651c36bfcf83607b1ee5ba76a7ad7  WIDE8.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  FINAL-OPEN.ndjson
597dac2575e9c17b69f8cfd5c7192e6a02c8100692dbc21b75ea45c8c3f30f36  MEDIAN-COUNTS.log
independent unsigned and oriented leaf tables [(2, 1), (3, 19), (4, 201), (5, 978), (6, 2679), (7, 4411), (8, 4755), (9, 3495), (10, 1834), (11, 698), (12, 199), (13, 42), (14, 7), (15, 1)] [(2, 8256), (3, 256624), (4, 2544316), (5, 11295432), (6, 26162932), (7, 34461104), (8, 27252854), (9, 13381316), (10, 4152839), (11, 816860), (12, 100667), (13, 7539), (14, 329), (15, 8)]
topologies 15434 csp residual candidates 10226068 direct stages [(0, 0), (1, 70517), (2, 5325312), (3, 2167906), (4, 1910160), (5, 752173)]
literal fallbacks by leaf [(7, 256591), (8, 276431), (9, 158677), (10, 51029), (11, 8714), (12, 707), (13, 24)] unique independent keys 752173
first adaptive width hist [(3, 70156), (4, 648493), (5, 29459), (6, 4012)] model checks 3668383 remaining 53
wide 7 certified 48 remaining 5
wide 8 certified 5 remaining 0
adaptive total hist [(3, 70156), (4, 648493), (5, 29459), (6, 4012), (7, 48), (8, 5)] model checks 3858327 final unresolved 0
independent median model counts [(2, 1), (3, 2), (4, 4), (5, 17), (6, 108), (7, 1343), (8, 25096)]
Exact host31 pass
00ee6e6a28300b9808bc71b238140c5ec9b02bf9db115d37c8e0342329cfac7f  census16.js
7e8c1d2009f4e6ea782b2a212fb1af0bd8fbbd42ae6b337879cc0b25327ea47a  CENSUS.log
25fb3328d89be33bee39d23e547417dde82a3e843afd78a35f7ae197eaf6d63e  scan16-robust.cpp
4f6c218253fa7efc68f538fc92efd380f2d8a823d9a8b08deba6e28cc6bca9c4  scan16-csp.cpp
e998feb1a3cd0d647b75b0c950c5a15fec442d64969c36ca52d342f931bd89f5  adaptive16-robust.js
41fd7e9083ac30b6c83bacf56c8370ed1ee4c174d7422127e37ccdb25e66bc7a  run-shard.sh
d4bd6429e9ae01d7fb31e63f3cc8bc7cc07e472c23b475f697d289bffa672a76  README.md
ec38a410d3e0c1b22457d2694406d1648cbef03394821e226666cf093d316fe5  PROOF.md
00ee6e6a28300b9808bc71b238140c5ec9b02bf9db115d37c8e0342329cfac7f  census16.js
7e8c1d2009f4e6ea782b2a212fb1af0bd8fbbd42ae6b337879cc0b25327ea47a  CENSUS.log
25fb3328d89be33bee39d23e547417dde82a3e843afd78a35f7ae197eaf6d63e  scan16-robust.cpp
4f6c218253fa7efc68f538fc92efd380f2d8a823d9a8b08deba6e28cc6bca9c4  scan16-csp.cpp
e998feb1a3cd0d647b75b0c950c5a15fec442d64969c36ca52d342f931bd89f5  adaptive16-robust.js
41fd7e9083ac30b6c83bacf56c8370ed1ee4c174d7422127e37ccdb25e66bc7a  run-shard.sh
55c3072f5618b8737eb8138a1158fc05e1f35a1462de52a482473925c1601886  wide.sh
96dba0e8e9d566e5f7850c8a1bb736d60762eeeab7fc28ab659c93c64797112c  median-count.cpp
e48b1a91461dad825ac7cec1540d53389b2c133208ddb812e08d66e036725e04  audit16.py
675e319f7d275c7d04895e5a816f6400ea09e6f51ea1a86a6cb81635442c1d7f  replay.sh
f2a2561275b42c5a29c787f9c305604ca591a8161b59aeb96c7d6212d4add347  OUTPUT.sha256
b53f7cc40370b86f294a8414ead991d4e8d2bdeab92ffd2657c1f51fa4b0958c  AUDIT.log
30ee5ed755d3fbd415a4433ff1b82274b10aac8556b530059de9d27562f842e3  SOLVER-PREFLIGHT.sha256
