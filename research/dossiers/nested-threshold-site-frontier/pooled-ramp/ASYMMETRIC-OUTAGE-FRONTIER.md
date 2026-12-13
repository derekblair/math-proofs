# Exact asymmetric outage frontier for two-signal rank-five ramps

**Written theorem, not Lean-verified.** Use four credential domains,
at most 130 physical sites (one or two slots per site), two local
ramp signals per domain, and pooled outer rank five. Local quotient
rank depends only on the number of available slots. Each full-rank
local threshold is at most 63. Maintain perfect ideal privacy against
one wholly disclosed domain and any 63 physical snapshots. The
minimum total slot count M to recover after one wholly unavailable
domain and f physical faults is:
```
    f even,  2 ≤ f ≤ 20:     M = 124+6f;
    f odd,   1 ≤ f ≤ 21:     M = 126+6f.
```
There is no assumption of equal roster sizes or an upper cap on
pair overlaps other than physical feasibility. For odd 7≤f≤19,
if one also requires recovery after f+3 physical faults when all
domains are online, the exact minimum rises to 129+6f.
These statements are for the stated rank-five ramp class, not
arbitrary encoders, triple-colocated sites, or cryptographic
primitives. They improve the [symmetric frontier](SYMMETRIC-OUTAGE-FRONTIER.md)
when f is odd.

At the concrete f=7, **168** slots attain 7 faults with a domain
down and 9 without. **171** slots are optimal if the no-domain
target is 10. The 172-slot symmetric alternative from the previous
proof additionally tolerates **eight** with a domain down.

## 1. Lower bounds without an overlap cap

Let n_i be roster sizes, T_i the threshold for full local rank two,
d_i=n_i−T_i the full-rank erasure slack, and c_ij the overlapping
site counts. A location hosts at most one slot per domain.
Write M=Σ_i n_i and O=Σ_(i<j)c_ij. Each pair overlap saves one
site relative to purely private slots, so O≥M−130.

Each d_i≥f−1: otherwise concentrating at most f physical
erasures in roster i can drop its signal rank to zero, and with
another domain wholly lost only four rows remain. Erasing exactly
d_i+2≤n_i slots suffices, so the argument includes small rosters.
Put D=Σ_i[d_i−(f−1)]≥0. Call a roster low if d_i=f−1.
Two low rosters must have c_ij≤f−1: an overlap of f could cause
each to lose one rank using only f physical faults. One more
wholly unavailable domain would then leave at most four rows.

For every pair, acquiring rank two in i and rank one in j would
join a wholly disclosed third domain to recover. Therefore
```
                        T_i+T_j−c_ij ≥65.
```
Indeed the two quotas T_i,T_j−1 cost their sum minus
min(c_ij,T_i,T_j−1) distinct physical sites. If a quota fits
entirely in the overlap, the cost is just the larger quota,
at most 63, contradicting privacy outright. Otherwise the
displayed inequality follows from exceeding 63 physical sites.
Substituting T=n−d and summing gives
```
        O ≤ 3M−6(63+2f)−3D,
        2M ≥ 248+12f+3D.                              (1)
```
This proves the even lower bound (the symmetric construction
attains it). For odd f, if D≥1 the integer bound is M≥126+6f.
If D=0 all overlaps are at most f−1. The site cap then gives
M≤130+6(f−1)=124+6f, so equality holds throughout (1) and
O=6(f−1). All pair inequalities must be equalities:
n_i+n_j=62+3f for all pairs. The right side is odd, impossible
already for any three roster sizes (three pair sums add to
an even integer). Thus the odd lower bound follows.

For the stronger no-domain target w=f+3, suppose M≤128+6f.
Equation (1) implies D≤2. Hence each d_i≤f+1, and its
rank can be dropped to zero by d_i+2≤f+3 local faults.
Two zeroed rosters would leave only four rows. Their
quota union must therefore exceed w, and by the same
two-roster quota formula
```
                 c_ij ≤ d_i+d_j−f.
```
If c_ij covers the smaller quota outright recovery would
already fail because the larger quota is ≤w; thus this
bound still holds when checking a large hypothetical overlap.
Summing now gives O≤6f−12+3D. Add this and the previous
upper bound for O; the D terms cancel:
```
       2(M−130) ≤ 2O ≤ 3M−390−6f,
       M ≥ 130+6f.
```
This contradicts M≤128+6f, proving the lower M≥129+6f.
At equality M=129+6f, the new construction below can
avoid the old premise that **every** roster is zeroable
by f+3 faults: its high roster requires f+4 locally.

## 2. Attaining the odd bound M=126+6f

Let N=(65+3f)/2. In order A,B,C,D use:
```
   roster sizes n:    (N−2,N−1,N−1,N)
   full-rank slack d: (f−1,f−1,f−1,f)
   pair overlaps:     AB, AC, AD, BC = f−1;  BD, CD = f.
```
All overlaps are pair-exclusive and the rest are private;
each roster has (67−3f)/2 private sites, nonnegative through
f=21. Total slots and physical sites are 126+6f and 130.
Full local thresholds T are ((63+f)/2,(65+f)/2,(65+f)/2,(65+f)/2).
Use the existing [Moore construction](RAMP.md) with independent
T_i−2 low-degree masks per domain. Distinct evaluation points
exist in GF(2^8). The Vandermonde proof works with these
nonidentical numbers of masks: rank one starts at T_i−1 and
two at T_i, and five pooled rows determine the secret.

Every pair satisfies T_i+T_j−1−c_ij≥64. A triple of rank-one
rosters needs at least the sum of its quotas minus its three
overlaps. The smallest resulting bound is (191−3f)/2≥64
(ABD, ACD, or BCD; ABC is two sites higher in the numerator).
Therefore at most two additional rank rows can be seen besides
a full domain, proving ideal 63-snapshot privacy.

With one domain unavailable, a single roster cannot lose
two ranks with at most f faults. The only pair that could
each lose one must be low–low, which needs at least
2f−(f−1)=f+1 sites. Thus f is the exact cap: f+1 local
losses in any low surviving roster already drop it to zero.
With no lost domain and f≥5, two rosters drop to zero
first at f+3 physical sites (two lows use their f−1 shared
sites and two more per roster). A 2+1+1 pattern needs
at least 3f+1 local losses, hence at least f+3 physical
sites, and four ones cost at least 2f physical sites.
No-domain recovery therefore lasts through f+2. The
special cases f=1,3 are not needed for the stronger
joint theorem, which starts at f=7.

## 3. Attaining M=129+6f for f and f+3 jointly

For odd 7≤f≤19, use three low rosters of size (61+3f)/2
and one high of size (75+3f)/2. Use full-rank slack f−1 on
the lows and f+2 on the high. Each low pair shares f−2
sites; each high–low pair initially shares f+2. This uses
129 physical sites. Split one high–low shared site into
two private sites to use exactly 130 without changing M;
all guarantees only improve. The initial private counts
are (65−3f)/2 on a low and (63−3f)/2 on the high.
The full local thresholds are (63+f)/2 and (71+f)/2
respectively.

All rank-two/rank-one pair quotas cost at least 64 sites,
as the upper admissible pair overlaps give exactly 64.
The rank-one triple quota requires at least (195−3f)/2
sites for three lows or (187−3f)/2 for a high and two
lows. Both exceed 63 for f≤19. One outage plus f physical
faults is safe, because only low rosters can lose any
rank at all and each low pair has overlap f−2<f.

With no whole domain lost and f+3 faults, the high
roster cannot lose both ranks (it needs f+4 locally).
Two lows losing both would require 2(f+1)−(f−2)=f+4
physical sites. A 2+1+1 pattern needs at least 3f+1
local losses, more than 2(f+3) for f≥7; four single
losses need more still. Thus the no-domain cap is
exactly f+3, as the two low zeroing quotas can be
achieved with f+4. The extra three slots over the
odd-optimum 126+6f trade for one extra no-domain fault.

The two f=7 layouts have 168 and 171 records. In the
matched ML-KEM-768/32-byte share/16-byte tag framing
these use 190,848 and 194,256 raw slot bytes respectively
before headers, signature, and optional verifiable reply
material. The 172-slot 8/10 layout uses 195,392.
The same verified-response envelope could convert Byzantine
replies into these erasures under its assumptions, but
this proof is about the ideal code and does not redo an
active security reduction or compute a concrete security level.

Reproducible finite checks cover 66 basic odd pair cases,
44 odd triple cases, 70 stronger-profile inequalities,
and exhaustive grouped physical faults for the 168 and 171
examples (183,480 and 343,619 patterns respectively). No
new Lean, independent review, priority or deployment claim.
```js
{
let proofs=0,roles=0,profiles=0;
const e=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const C=(n,k)=>{if(n<k)return 0n;let z=1n;for(let j=1n;j<=BigInt(k);j++)z=z*(BigInt(n)+1n-j)/j;return z;};
for(let f=1;f<=21;f+=2){
 const n0=(65+3*f)/2,n=[n0-2,n0-1,n0-1,n0],d=[f-1,f-1,f-1,f],T=n.map((v,i)=>v-d[i]);
 const a=[f-1,f-1,f-1,f-1,f,f],M=n.reduce((p,q)=>p+q,0);
 if(M!==126+6*f||M-a.reduce((p,q)=>p+q,0)!==130)throw Error("site total");
 for(let k=0;k<6;k++){
  const [i,j]=e[k];
  if(T[i]+T[j]-1-a[k]<64||d[i]+d[j]+2-a[k]<=f||T[i]>63||T[j]>63)throw Error("rank pair");
  proofs++;
 }
 for(let o=0;o<4;o++){
  const w=T.reduce((t,v,i)=>t+(i===o?0:v-1),0)-a.reduce((t,v,k)=>t+(e[k].includes(o)?0:v),0);
  if(w<64)throw Error("rank triple");roles++;
 }
 if(f>=5&&Math.ceil((3*f+1)/2)<f+3)throw Error("no-domain ranks");
}
const n=[41,42,42,43],a=[6,6,6,6,7,7],types=[[0],[1],[2],[3],...e],loss=Array(4).fill(0);
const first=[Infinity,Infinity];
function visit(i,k){
 if(i===types.length){profiles++;for(let d=-1;d<4;d++){
 const r=loss.reduce((t,l,j)=>t+(j===d?0:Math.max(0,Math.min(2,(j===3?9:8)-l))),0);
 if(r<5)first[+(d>=0)]=Math.min(first[+(d>=0)],k);
 }return;}
 for(let j=0;j<=Math.min(i<4?23:a[i-4],10-k);j++){
  types[i].forEach(x=>loss[x]+=j);visit(i+1,k+j);types[i].forEach(x=>loss[x]-=j);
 }
}
visit(0,0);
if(first[0]!==10||first[1]!==8)throw Error("first failures");
const B=12n*C(35,7)*C(37,8);
console.log({proofs,roles,profiles,first,B:String(B)});
}
{
const e=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], types=[[0],[1],[2],[3],...e];
function replay(n,a,d,upper){
 const loss=[0,0,0,0],priv=n.map((x,i)=>x-a.reduce((s,b,j)=>s+(e[j].includes(i)?b:0),0));
 const first=[Infinity,Infinity];let profiles=0;
 function go(i,k){
  if(i===types.length){
   profiles++;
   for(let absent=-1;absent<4;absent++){
    let total=loss.reduce((s,v,j)=>s+(j===absent?0:Math.max(0,Math.min(2,d[j]+2-v))),0);
    if(total<5)first[+(absent>=0)]=Math.min(first[+(absent>=0)],k);
   }return;
  }
  for(let x=0;x<=Math.min(i<4?priv[i]:a[i-4],upper-k);x++){
   types[i].forEach(j=>loss[j]+=x);go(i+1,k+x);types[i].forEach(j=>loss[j]-=x);
  }
 }
 go(0,0);return {profiles,first};
}
let z=0;
for(let f=7;f<=19;f+=2){
 const nl=(61+3*f)/2,nh=(75+3*f)/2,n=[nl,nl,nl,nh],a=[f-2,f-2,f+1,f-2,f+2,f+2],d=[f-1,f-1,f-1,f+2],T=n.map((x,i)=>x-d[i]);
 if(n.reduce((s,x)=>s+x,0)!==129+6*f||n.reduce((s,x)=>s+x,0)-a.reduce((s,x)=>s+x,0)!==130)throw Error("site cap");
 for(let k=0;k<6;k++){
  const [i,j]=e[k];
  if(T[i]+T[j]-1-a[k]<64)throw Error("privacy pair");
  if(d[i]+1+d[j]+1-a[k]<=f&&d[i]===f-1&&d[j]===f-1)throw Error("available pair");
  if(i!==3&&j!==3&&d[i]+2+d[j]+2-a[k]<f+4)throw Error("whole domain healthy");
  z++;
 }
 for(let o=0;o<4;o++){
  const cost=T.reduce((p,x,i)=>p+(i===o?0:x-1),0)-a.reduce((p,x,i)=>p+(e[i].includes(o)?0:x),0);
  if(cost<64)throw Error("privacy triple"); z++;
 }
}
const first=replay([41,42,42,43],[6,6,6,6,7,7],[6,6,6,7],10);
const more=replay([41,41,41,48],[5,5,8,5,9,9],[6,6,6,9],11);
if(first.first.toString()!=="10,8"||more.first.toString()!=="11,8")throw Error("exact profile");
console.log({z,first,more});
}
```
