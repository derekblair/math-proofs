# Integer weighted threshold lower bound by scaling at infinity

**Written extension.** The one-bit [weighted comparison lower bound](IMPLICIT-THRESHOLD-LOWER-BOUND.md)
continues to hold if correctness is promised **only on positive
integer weights and integer thresholds of unrestricted magnitude**.
For weighted triangles it gives T(W+1)^3=Ω(n³) in the same
read-only arithmetic comparison model. T and W must be uniform
over magnitudes, counting operations on atomic field values.
It covers bounded-error randomized comparisons, including
uniform expected T with all-run workspace W. It is not a bound
for Boolean, polynomial-bit-weight or bit-RAM inputs.

The previous proof used two real thresholds arbitrarily close
to the true score. On integers a predicate may put its root
strictly between successive thresholds, so the exact
factor z−P(x) need not divide that predicate. The new argument
finds the factor in its highest weighted-degree part and uses
two independent formal perturbation scales to avoid explicitly
computing that part.

## Integer convergence to the boundary

Use the same homogeneous polynomial P of constant degree d.
Fix a tape, and express each rational trace comparison, and
each divisor tested by arithmetic, as a numerator and
denominator computed by the ordinary fraction recurrence.
Only prefixes mathematically defined on some input need be
considered. This represents nonzero divisors by nonzero
polynomials. For an identically zero comparison numerator
its value is always zero wherever defined. Each nonzero
polynomial F(u,v) in this finite list has a largest weighted
degree b under weight 1 per u-coordinate and weight d for v.
Write F_top for its nonzero part of degree b.

Suppose that on this tape none of the nonzero highest parts
vanishes identically under v=P(u). For almost every real
u in [1,2]^p, all the F_top(u,P(u)) are then nonzero.
For positive integer L set x_L=floor(Lu) coordinatewise,
and consider the two integer inputs
```
     (x_L, P(x_L))   and   (x_L, P(x_L)+1).
```
The floor operation is a choice of mathematical test inputs,
not an operation given to the algorithm. On both inputs,
F(x_L,z)/L^b converges to F_top(u,P(u)), since x_L/L→u and
z/L^d→P(u). Every nonidentically zero predicate has the
same eventual sign on the two inputs along every relevant
prefix, and divisors stay nonzero. At each common executed
instruction the two traces therefore agree for sufficiently
large L, including branches and their chosen probe indices.
Both the equality and ≥ problems have different true answers
on these two inputs.

In a deterministic algorithm this is impossible for all L.
In a randomized one use the same tape on both inputs. For
every u,L joint success probability is at least 1/3
when pointwise success is at least 2/3. If no tape had
a vanishing highest part, integrating over u then applying
Fubini and dominated convergence would give a limit of zero.
As before, for uniform expected T first truncate at 24T,
retaining joint success at least 1/4. Thus some fixed tape
and prefix yield a polynomial F computed through its
numerator or denominator recurrence, with
```
                F_top(u,v)=(v−P(u))^e Q(u,v)
```
for e≥1 and Q(u,P(u)) not identically zero. This follows
from divisibility by the monic linear polynomial v−P(u).
It does not require F itself to vanish on the integer
threshold.

## Simulate without expanding the highest part

The fraction recurrence stores two words per original register;
addition, subtraction, multiplication, and division combine
the pairs by polynomial operations, and extracting a particular
numerator or denominator uses no long-term storage. Thus F
has a division-free fixed-read computation using O(T) time
and O(W+1) arithmetic words. Form a scaled evaluator
```
         F_η(u,v) = η^b F(u/η, v/η^d).
```
One pass through the same instructions computes it with
constant-factor overhead; the public powers of η can be
treated as literals. Although its implementation uses poles,
as a formal polynomial in η,u,v it has no negative η power
and specializes to F_top at η=0.

Use the modified Newton loop from the real threshold proof,
with F_η and its partial v derivative in place of F and F_z.
Use a distinct public δ for the starting displacement
v_0=P(c)+δ and for the fresh independent perturbations
a_i δ^(d+1) following each update. At **η=0 with δ still
formal**, F_η specializes to F_top. Every full Newton
ratio at that stage has nonzero denominator at the generic
tag basepoint, because its v argument is initially
transcendental via δ and subsequently gains the fresh a_i.
Thus specialization in η commutes with the rational updates
and the square-zero tagging at u=c. One can see this by
using F_η as its polynomial input-output map for this
argument, not trying to set η=0 in its scaled code.
For each basis selector query y the decoded full coefficient
has a well-defined iterated expansion
```
                L_y(D,η,δ)|_(η=0) = D[y] + O(δ)
```
after dividing by the same public face factor. The previous
Newton argument at η=0 proves this since the tag order is
at most d.

Apply the register transition-packet argument **before**
specializing either parameter: η and δ are public field
elements and the schedule is fixed and length O(T).
The Jacobian of the decoded functions in all D[y] first
specializes at η=0 and then reduces modulo δ to the identity.
It therefore has full rank already over the field containing
both public formal parameters. The chain rule forces the
same number of private transition parameters, and summing
over the disjoint selector blocks gives
```
              T(W+1)^(1+ceil(h/(h−s))) = Ω(n^(h+s)).
```
At no point do we extract coefficients or specialize
individual packets as actual machine operations.

For signed-integer inputs with an implicit threshold of zero,
a separate simple graph reduction also applies: append one
disjoint triangle with edge weights 1,1,−z. The triangle
total becomes P(x)−z, and each read of the enlarged graph
returns an original weight or a public constant or −z.
The reduction extends to one disjoint k-hyperclique
in the h-uniform problem. Thus zero and sign testing of the
signed weighted total obey the bound as well. This is not
ordinary detection of whether a triangle exists.

No independent review, Lean or priority claim. The following
exact small replay tests stability and an integer predicate
whose first vanishing face, rather than the predicate itself,
contains the boundary factor.
```js
let seed=41301, pairs=0, forced=0;
const r=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%m;};
const sg=x=>x===0n?0:x<0n?-1:1;
for(let it=0;it<500;it++){
 const d=2+r(4),u=BigInt(2+r(17)); let a=[];
 for(let j=0;j<8;j++)a.push([BigInt(1+r(51))*BigInt(r(2)?1:-1),r(8),r(7)]);
 if(it%3===0){ // Leading weighted face is v - u^d; lower term changes the integer boundary offset.
   a=[[2n,0,1],[-2n,d,0],[-1n,0,0]];
 }
 const k=Math.max(...a.map(([,i,j])=>i+d*j)), L=2n**28n, x=L*u, z=x**BigInt(d);
 const val=(x,z,bound)=>a.reduce((p,[b,i,j])=>!bound||i+d*j===k ? p+b*x**BigInt(i)*z**BigInt(j) : p,0n);
 const lead=val(u,u**BigInt(d),true),s=sg(val(x,z,false)),t=sg(val(x,z+1n,false));
 if(lead!==0n&&(s!==sg(lead)||t!==sg(lead)))throw Error("leading sign mismatch");
 if(s!==t){if(lead!==0n)throw Error("boundary face mismatch");forced++;}
 pairs++;
}
console.log({pairs,forced});
```
