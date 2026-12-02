# Critical adaptive categorical KL: polynomial bound on all mixed budgets

Written proof, not Lean-verified or independently reviewed. No priority claim. Let G_(n,d)(1) be the supremum of the critical moment E exp(D), D=Σ_i K_i log(K_i/A_i), over adapted observations in the d-simplex with realized predictable budgets A. Then the preceding lower bounds and this mixed-sector completion give
```
G_(n,3)(1) between c n^(5/2) and C n^(5/2)(1+log n),
G_(n,d)(1) = O_d(n^((3d−4)/2)(1+log n))  for fixed d≥4.
```
The exact polynomial exponent for d=3 is therefore 5/2. For d≥4 the existing lower bound is Ω_d(n^(5(d−1)/4)); the polynomial exponent is not settled. Results for d=2 are unchanged. This rules out exponential growth at the critical tilt for every fixed d, but it does not remove the logarithm at d=3 or settle the critical maximum over times.

## Mixed-budget sector

Fix in advance the identity of R, r≥1 rare labels whose terminal A_i≤1, and C, c≥2 regular labels whose terminal A_i≥1. Write q_t=Σ_{i∈R} p_{ti}. The claim for this sector is
```
E[exp(D) 1_sector] ≤ C_d n^(3r/2) (sqrt(n))^c (1+log n)^(c−1).
```
It suffices to prove it for categorical observations: [conditional vertex rounding](RANDOM-BUDGET-VERTEX-ROUNDING.md) gives the same A pathwise and conditional Jensen for this sector. Assume n>d, with bounded small n handled by d^n: each fixed categorical history has conditional path weight times its exp(D) at most 1 for natural filtrations by per-label AM–GM, and the Bellman reduction extends the bound to arbitrary filtrations. Alternatively the argument below and the preceding near-vertex bound can treat bounded small n by the same normalized recursions with constants depending only on d.

Use the Poisson decomposition
```
D = Σ_i g(k_i,a_i),   g(k,a)=k log(k/a)−k+a,
```
as the totals of k and a are both n. Each regular term has the dual form sup_λ [λ k−a(exp λ−1)]. For a≥1 and k≥1 the ideal λ*=log(k/a) lies in [−log n,log n]. Rounding downward loses k(exp δ−1−δ)≤kδ²/2. For positive tilts use a mesh of size 1/M, M=ceil(sqrt(n)), so the loss is at most 1/2 per label. For negative tilts round u=exp(λ*/2) down to a multiple u' of 1/M (or include 1 explicitly). Because u≥1/sqrt(n), u'≥u/2, and |δ|=2 log(u/u')≤4/(M u), while k=a u²≤n u². This gives bounded loss even near zero u. For k=0 the smallest available u'=1/M has score loss a/M²≤1. One regular label has budget a≥n/d, so its positive tilt is at most log d; specify its identity by trying at most c choices, not by an adaptive choice of grid. It uses O_d(sqrt(n)) points across both signs; each other regular label uses O(sqrt(n)(1+log n)). Therefore a finite predetermined grid, with O_d(n^(c/2)(1+log n)^(c−1)) vectors in total, approximates the regular score sum within a dimension-dependent constant.

For each fixed regular grid vector λ define its Poisson likelihood along the original path:
```
L_t = exp(Σ_{i∈C} λ_i K_{t,i} − Σ_{i∈C} A_{t,i}(exp λ_i−1)).
```
The following calculation bounds its product with the rare score, rather than applying Hölder to separate correlated variables.

## The combined one-step potential

At time t use
```
H_t = L_t ∏_{i∈R:k_i>0} (k_i−1)! / a_i^k_i ,
```
where k_i,a_i are the time-t rare count and predictable budget. If k_i>0 then a_i>0 almost surely. At the next step write p_i for its probabilities, q=Σ_R p_i, S=Σ_C p_i exp λ_i, and x_i=p_i/(a_i+p_i) for each rare i (0 if both vanish). Let P=∏_R(1−x_i)^k_i, with the zero-exponent convention, and z=Σ_R k_i x_i. The factor L_{t+1}/L_t includes exp(1−q−S) for every next label, plus exp λ_j exactly for a regular jump to j. Summing the ratios H_{t+1}/H_t weighted by their next-outcome probabilities gives:
- From all regular jumps: exp(1−q−S) P S.
- From all old rare jumps (k_i>0): exp(1−q−S) P z.
- From a specified new rare label i (k_i=0): exp(1−q−S) P x_i≤e.

These identities follow by factoring out the denominator updates on all rare counts; an old count increment supplies an extra factor k_i/(a_i+p_i), and a new increment supplies 1/(a_i+p_i). Terms for impossible jumps are zero. The ordinary (regular or old rare) total is **at most one**, since P≤exp(−z) and
```
exp(1−q−S) P (S+z) ≤ exp(1−(S+z))(S+z) ≤ 1.
```
The last inequality holds for every S+z≥0. In particular negative regular tilts require no rare-probability domination assumption. The Poisson score subtracts one per rare count; that subtraction is preserved throughout this calculation.

Partition histories by the identities and times of the first appearances of observed rare labels. For a fixed schedule with h≤r such appearances, allow only its specified new jump at each required time and only ordinary jumps at other times. By the preceding conditional estimates and the tower property, E[H_n 1_schedule]≤e^h. This works with arbitrary filtrations; dropping nonmatching future branches never increases the nonnegative expectation. There are at most Σ_(h≤r) binom(n,h) (r)_h=O_d(n^r) schedules. At terminal time, on the budget sector, Stirling yields
```
exp(Σ_R g(k_i,a_i)) L_n
 ≤ exp(r) H_n ∏_{i∈R:k_i>0} [k_i^k_i exp(−k_i)/(k_i−1)!]
 ≤ C_d n^(r/2) H_n .
```
The omitted rare counts equal zero and their factors exp(a_i) are already covered by exp(r). All estimates apply only to finite nonnegative variables on their supported faces, and conditional inequalities also hold for nonnegative extended expectations by monotone limiting if needed. Summing the schedules and then the regular grid proves the mixed bound.

## Combine sectors

When all labels are regular use the [regular grid bound](RANDOM-BUDGET-CATEGORICAL-CRITICAL-REGULAR.md), O_d((sqrt(n)(1+log n))^(d−1)). When only one is regular, use the [near-vertex bound](RANDOM-BUDGET-CATEGORICAL-CRITICAL-SPARSE.md). For r≤d−2 the mixed exponent 3r/2+c/2=d/2+r is largest at r=d−2, where c=2 and only one log remains. Smaller mixed exponents absorb their additional polylog factors. There are finitely many choices of sectors for fixed d. The lower for d=3 is the earlier [independent sparse phase construction](RANDOM-BUDGET-CATEGORICAL-LOWER.md). No new lower is asserted.

## Independent exact branch identity control

The following BigInt control compared 50,937 exact branch ratios with the derived recurrence on rational transition weights, including common choices, first appearances, repeated rare labels, and zero rare budgets. It factors off the common exponential term. The analytic inequality exp(1−u)u≤1 is not a numerical check.

```js
let checks=0,newLabels=0,oldLabels=0,common=0,seed=97;
function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n}
const Q=(a,b=1)=>[BigInt(a),BigInt(b)], mul=([a,b],[c,d])=>[a*c,b*d], div=([a,b],[c,d])=>[a*d,b*c], eq=([a,b],[c,d])=>a*d===b*c;
const pow=(x,n)=>n===0?Q(1):[x[0]**BigInt(n),x[1]**BigInt(n)];
function fac(n){let x=1;for(let j=2;j<=n;j++)x*=j;return x}
function pot(a,k){return k===0?Q(1):div(Q(fac(k-1)),pow(Q(a,4),k))}
for(let it=0;it<18000;it++){
 const r=1+rnd(3), c=2+rnd(2), d=r+c, k=Array.from({length:r},()=>rnd(5));
 let a=k.map(x=>x>0?1+rnd(7):rnd(8)), p=Array(d).fill(0);
 for(let s=0;s<4;s++)p[rnd(d)]++;
 let x=a.map((v,i)=>v+p[i]===0?Q(0):Q(p[i],v+p[i]));
 let P=x.reduce((s,[u,v],i)=>mul(s,pow([v-u,v],k[i])),Q(1));
 let H=a.reduce((s,v,i)=>mul(s,pot(v,k[i])),Q(1));
 for(let l=0;l<d;l++)if(p[l]){
   let W=l<r?Q(1):Q([1,2,4,9][rnd(4)],4);
   let after=a.reduce((s,v,i)=>mul(s,pot(v+p[i],k[i]+(i===l))),Q(1));
   let trueRatio=mul(mul(Q(p[l],4),W),div(after,H));
   let normalized=l<r?mul(P,mul(Q(Math.max(k[l],1)),x[l])):mul(P,mul(Q(p[l],4),W));
   if(!eq(trueRatio,normalized))throw Error("normalized branch mismatch");
   checks++;if(l>=r)common++;else if(k[l])oldLabels++;else newLabels++;
 }
}
console.log({checks,newLabels,oldLabels,common});
```
