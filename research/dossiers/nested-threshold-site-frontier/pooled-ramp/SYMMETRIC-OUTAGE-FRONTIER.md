# Exact 130-site outage frontier beyond six physical faults

**Written theorem.** Keep four credential domains and perfect
ideal privacy against one whole-domain disclosure plus any 63
physical snapshots. In the symmetric pair-only roster class with
cardinality-determined recovery, the minimum capsule count for
recovery after one whole-domain outage plus f physical faults,
for 1≤f≤20, is
```
           130 + 6a,     a = largest odd integer ≤ f.
```
It is attained using exactly 130 physical sites, with a common
overlap of a sites in each domain pair and no triple sites. For
even f, the same lower bound applies without equal rosters or
equal overlap sizes, **if** each roster has at most 63 slots and
every overlap is at most f, still with at most two slots per
site and cardinality-determined recovery. No bound is claimed
for unrestricted sharing or arbitrary locations with larger
pair overlaps.

In particular moving from 160 to **172** capsules on the same
130 sites raises the guaranteed physical fault union from six
to **eight** after one domain is lost, and from eight to **ten**
with no whole-domain loss. The original 63-snapshot disclosure
policy is unchanged. This is a coding/architecture result,
not an improved primitive or stronger concrete cryptanalytic
security; the passive witness reduction actually loses more.

## 1. A two-roster obstruction without a ramp assumption

Consider first arbitrary roster sizes n_i≤63 with only private
or pair-shared sites, and any recovery rule that is determined
by the per-domain number of available slots and is monotone.
In the lower bound, two full samples with identical roster
counts must agree on whether the secret is determined.
This includes the local-rank/Moore ramp family, regardless of
local mask count or signal width.

Fix a pair of domains i,j with overlap c. Pick a third domain
to be the wholly unavailable one in the recovery experiment,
and call the fourth h. Of the f further outages, first place
min(c,f) on the i,j overlap, then use the remaining outages
on i sites not in j. If a roster has fewer than f available
sites it can simply be wholly erased by physical outages;
a privacy snapshot of the other roster (at most 63 sites)
plus h then contradicts recovery immediately. Otherwise
the two local survivor counts are n_i−f and n_j−min(c,f).
Outages incident with h only decrease its available count,
so giving h in full dominates that recovery vector.

A disclosure of h plus enough sites to attain these same
two local counts must therefore reveal the secret. To meet
quotas u,v in two rosters costs exactly
u+v−min(c,u,v) sites: take the mutual locations first
up to the smaller quota and fill the deficits. If either
quota is less than c, the site cost is at most 63 outright.
Otherwise the strict privacy requirement gives
```
                 n_i+n_j−c−f−min(c,f) ≥ 64.             (1)
```
The snapshot placements need not be complements of the
outages; this is where cardinality-determined recovery
is used. It is not assumed that arbitrary linear codes
with the same counts behave equally at different site sets.

For even f in a layout with all overlaps c≤f, sum (1)
over the six pairs. With M total slots and O total pair
overlap, 3M−2O−6f≥384. Pair-only sites and the site cap give
O≥M−130, hence M≥124+6f, as claimed.

For the symmetric model put n=n_i and c the common overlap.
The site cap forces c≥c_min(n)=max(0,ceil((4n−130)/6)).
Let n0=(65+3a)/2, where f=a or a+1. Then c_min(n0−1)=a.
The left side of (1) evaluated at c_min(n) is nondecreasing
in n, since c_min can increase by at most one per increment
of n. At n0−1 that side is at most 63. Therefore there is
no feasible n<n0. The small-roster cases of the argument
above are legitimate here because n<n0≤61. This proves the
symmetric lower bound for every allowed f, not only the
values sampled by a computer.

## 2. The matching layout and exact rank thresholds

Use n=(65+3a)/2 per domain, a sites shared exclusively by
each pair, and n−3a private sites per domain. Their counts
are nonnegative for 1≤a≤19 and 4n−6a=130. Use the existing
[two-signal Moore/ramp construction](RAMP.md), with
m=n−a−2 local masks and global reconstruction rank five.
All local evaluation points fit in the same GF(2^8) subfield.
The number m replaces 33 in the old polynomial degree
and local Vandermonde calculation; full local rank is two
and requires n−a observed slots, while rank one starts at
n−a−1.

After 63 snapshots and one full disclosure (rank two),
the surviving domains can provide at most two more rows.
A rank-two and rank-one combination across two domains
needs 2n−3a−1=64 sites. Three rank-one domains need at least
3(n−a−1)−3a=3n−6a−3≥66, because a≤19.
These are the only minimal patterns yielding three extra
rows. The Moore ideal privacy argument therefore applies,
also for adaptive classical read transcripts.

After one whole-domain outage the remaining three start
at six rows. Losing two rows requires either one roster
to lose a+2 local slots or two rosters to lose a+1 each.
The latter costs at least 2(a+1)−a=a+2 physical sites.
Thus a+1 physical faults are always tolerable; a+2 private
outages in one roster give a failing cut (if that roster
has fewer private sites, any a+2 of its own physical sites
lose its two rows just as well).

With no whole domain unavailable, failure needs four
lost rows. Two zeroed rosters cost at least a+4 sites.
A 2+1+1 rank loss requires 3a+4 local losses and so
at least ceil((3a+4)/2) physical sites. Four single-rank
losses require at least 2(a+1) sites. For a≥3, all these
bounds are at least a+4; that count is achieved by using
the a mutual sites and two more private sites in each of
two rosters. Therefore the exact no-domain cap is a+3
for a≥3. At a=1 it is three instead, since four overlap
sites on a four-cycle each remove two local slots and
lose one rank from each domain.

These are exact recoverability limits of the accepted
linear symbol interface. They translate into the earlier
[verified-reply Byzantine model](BYZANTINE-ENVELOPE.md)
using authenticated opens to convert a false reply to an
erasure. Do not add independent full crash and dishonest
budgets. The [compact list alternative](COMPACT-LIST-ENVELOPE.md)
needs its own algorithm/size accounting with the changed
roster size and is not asserted fast here.

## 3. Explicit 172-slot comparison and passive witness cost

For f=8 choose a=7, n=43, m=34. The exact fault union caps
are 8 with one wholly lost domain and 10 without. For a
known honest survivor mask in either case one can use two
36-reply rosters and one 35-reply roster (107 slots). In
the no-domain case, three incomplete rosters would require
at least 24 local losses, greater than the maximum 20.
In the one-domain case two incomplete rosters would require
nine physical losses. The remaining rank condition supplies
a third roster. This is a reply-count statement, not a
network query or latency bound.

In matched ML-KEM-768/32-byte share/16-byte inner-tag framing
the 172 slot records total 195,392 bytes, or 13,632 more than
181,760 for 160 slots. Headers and signatures are excluded.
The new code is not wire-smaller than the original at its
lower six-site availability requirement.

For the passive fixed-witness comparison, the same two modes
from [the earlier sampler](witness/TOPOLOGY_WITNESS.md) work:
* Mode A marks two domains and chooses 9 positions uniformly
  in each. Their complements give zero local rows.
* If Mode A has zero survival, two nondisclosed domains must
  each have exactly 35 observed positions. (35+35−7=63,
  but 36+35−7=64.) These are the two tight rosters; all
  their seven shared sites are seen, and all snapshots are
  spent within their union. Mode B guesses omitted/light
  roles (probability 1/12), then picks 8 of the respective
  36 nonmutual tight-domain sites and 9 of the 29 light sites
  shared with neither tight domain. The 8+8+9 supports leave
  four quotient rows outside. On such a critical cut
  Mode B survives with probability 1/[12 C(36,8)^2].

For Mode A, clip sorted exposure counts x≤y≤z to 35.
The minimal number of sites needed for three quotas is
```
 x+y+z − min{3a, floor((x+y+z)/2), x+y, x+a}.
```
Indeed for a proposed p assigned mutual sites, each of the
three opposite-pair allocations is at least max(0,p−quota)
and at most a, with their sum p. Feasibility gives precisely
the four displayed upper bounds on p. Filling residual
single-roster quotas never increases the site count beyond
the resulting expression; an unassigned shared site can
always be used to supply a needed slot. This proof allows
overcovering unrequested rosters. Enumerating the clipped
feasible triples gives the minimum positive Mode A numerator
6,906,900 in units of 1/[6 C(43,9)^2], attained at
(15,34,35). For attainment, use all 21 shared sites among
these three and add 1,20,21 sites exclusive to their
induced three-roster diagram.

Balancing the two modes gives survival floor
6,906,900 / 75,896,708,077,758,960,360,150,
about 53.287 bits of survival-factor loss. With up to 25
witness slots and the older two-challenge-bit hybrid bound,
the KEM term incurs about 58.931 bits, versus 50.094 for
the 160-slot topology. The good availability gain thus
has a real proof tradeoff; no concrete security bits are
inferred from these factors. Active-proof transfer would
retain its separate signature, integrity and other terms.

The exact replay checks all pairwise lower comparisons for
f≤20 in this symmetric range, finite rank quotas, 351,000
grouped fault profiles for the 172-slot example, and 8,078
clipped witness cuts. The general constructions and lower
bounds above do not depend on those experiments. No new Lean
or independent review, no privilege, device, or deployment
test and no priority claim.
```js
{
let profiles=0,lower=0,closed=0;
const S=(x,y,z,a)=>x+y+z-Math.min(3*a,Math.floor((x+y+z)/2),x+y,x+a);
for(let a=1;a<=19;a+=2){
 const n=(65+3*a)/2,m=n-a-2;
 for(let f of [a,a+1])for(let N=1;N<n;N++){
  const A=Math.max(0,Math.ceil((4*N-130)/6)); if(3*A>N)continue;
  if(Math.min(f,N)===N){if(N>63)throw Error("full cover");}
  else{const q1=N-f,q2=N-Math.min(A,f);
  if(q1+q2-Math.min(A,q1,q2)>63)throw Error("smaller roster missed");}
  lower++;
 }
 for(let i=0;i<=2;i++)for(let j=i;j<=2;j++)for(let k=j;k<=2;k++){
  if(i+j+k>=3&&S(i?m+i:0,j?m+j:0,k?m+k:0,a)<=63)throw Error("rank exposure");
  if(i+j+k>=2&&S(i?a+i:0,j?a+j:0,k?a+k:0,a)<=a+1)throw Error("rank loss");
  closed++;
 }
}
const types=[[0],[1],[2],[3],[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],loss=Array(4).fill(0),first=[Infinity,Infinity];
function visit(i,k){
 if(i===types.length){
   profiles++;
   for(let d=-1;d<4;d++){
    let r=loss.reduce((a,l,i)=>a+(i===d?0:Math.max(0,Math.min(2,9-l))),0);
    if(r<5)first[Number(d>=0)]=Math.min(first[Number(d>=0)],k);
   }
   return;
 }
 for(let x=0;x<=Math.min(i<4?22:7,11-k);x++){
  types[i].forEach(d=>loss[d]+=x);visit(i+1,k+x);types[i].forEach(d=>loss[d]-=x);
 }
}
visit(0,0);
if(first[0]!==11||first[1]!==9)throw Error("n=43 exact cut");
console.log({lower,closed,profiles,first});
}
{
function C(n,k){if(n<k)return 0n;let z=1n;for(let j=1n;j<=BigInt(k);j++)z=z*(BigInt(n)-j+1n)/j;return z}
let best=null,cut=null,cuts=0;
for(let x=0;x<=35;x++)for(let y=x;y<=35;y++)for(let z=y;z<=35;z++){
 const s=x+y+z,cost=s-Math.min(21,Math.floor(s/2),x+y,x+7);
 if(cost>63)continue;
 const [p,q,r]=[x,y,z].map(i=>C(43-i,9));
 const value=p*q+p*r+q*r;
 if(value>0n&&(best===null||value<best)){best=value;cut=[x,y,z];}
 cuts++;
}
const D=6n*C(43,9)**2n,B=12n*C(36,8)**2n;
if(best!==6906900n||D!==1908048098668680150n||B!==10988258122987200n||best*B+D!==75896708077758960360150n)throw Error("witness floor");
console.log({cuts,cut});
}
```
