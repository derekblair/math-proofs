# Conditional vertex rounding for random predictable KL budgets

**Written proof, not Lean-verified or independently reviewed.** For fixed horizon n, worst-case random-predictable-budget KL moments for arbitrary adapted simplex-valued observations are exactly the corresponding worst-case moments for adapted categorical draws. This applies even to contributions from any budget sector. In particular, all sharp binary orders proved in this draft hold for arbitrary adapted [0,1]-valued variables, and the sharp categorical subcritical order holds for general adapted simplex values. This does not resolve the remaining critical categorical sectors or claim priority.

## Stronger conditional comparison

Let X_t in the d-simplex be F_t-measurable and p_t=E[X_t|F_{t−1}]. Put S_t=Σ_{i≤t} X_i and A_t=Σ_{i≤t} p_i. Extend the probability space by independent uniforms U_t, independent of the whole original filtration. Set Y_t=e_j when U_t is in the j-th interval of lengths X_{t,1},…,X_{t,d}; assign interval endpoints consistently. Let G_t=F_t∨σ(U_1,…,U_t), and K_t=Σ_{i≤t}Y_i.

Conditioning first on F_t and U_1,…,U_{t−1} shows E[Y_t|G_{t−1}]=E[X_t|G_{t−1}]=p_t. Thus the categorical process has **exactly the original predictable budget on each path**, not merely its average or law. On conditioning on F_n, E[K_n|F_n]=S_n. More generally this holds for K_τ and S_τ at any original stopping time τ≤n: expand the stopped sums and take the F_n-measurable indicators out. The stopped categorical process uses the same budget A_τ under the enlarged filtration.

Therefore for any original F_n-measurable parameter Z and any measurable convex payoff φ_z(s) with the relevant conditional expectations defined, conditional Jensen gives
```
φ_Z(S_τ) ≤ E[φ_Z(K_τ) | F_n].
```
In particular Z can include A_τ, τ, or the indicator of a budget sector. This comparison is not a distributional claim about K versus S after projecting away Z. The categorical upper candidate may retain auxiliary information in its filtration. All earlier categorical bounds here already allow that.

Apply this with φ_(a,t)(s)=exp(u Σ_j s_j log(s_j/a_j)) for u≥0, multiplied by a nonnegative budget indicator if desired. For fixed a this is convex in s. On a coordinate with a_j=0, s_j and the corresponding rounded count are zero almost surely: p_{i,j}=0 implies X_{i,j}=0 almost surely on that predictable event, and its U_i interval has length zero. Work on that face with 0 log(0/a)=0, so conditional Jensen need not evaluate any singular logarithm. The same transfer works for convex nondecreasing payoffs of the score, such as (score−b)_+. It does not transfer raw tail indicators by Jensen. At τ=0 define the score as zero.

Since categorical observations are themselves simplex-valued, taking suprema gives equality for every such payoff. Thus for d=2 the earlier Θ_u((log n)^u(loglog n)^(u/2)) at fixed 0<u<1, Θ(n^1.25) at u=1, and unboundedness at u>1 carry over. For fixed d≥2 and fixed 0<u<1 the earlier Θ_{d,u}((log n sqrt(loglog n))^((d−1)u)) likewise carries over. Here and in the preceding reports, n→∞ for the displayed orders. No appeal to independence of X_t is made.

## No-extra-information variant at fixed n

For bounded continuous terminal F(s,a) convex in s, the global supremum at a fixed starting state can also be attained by a categorical policy with no extra observations. On the compact reachable state slices define V_0=F and
```
V_{m+1}(s,a)=max_{p∈simplex} Σ_j p_j V_m(s+e_j,a+p).
```
Continuity follows from maximizing a continuous function on a fixed compact set, and convexity in s follows from positive averaging and taking the pointwise maximum. This recursion upper-bounds any adapted X by its conditional chord inequality at each step. Conversely choose a maximizing p at each node of the finite categorical history tree, which is sufficient without any global measurable-selector assumption. The process starts at a deterministic state. For the KL exponential use the continuous payoffs exp(u Σ_j s_j log(s_j/(a_j+ε))), monotonically increasing as ε decreases to zero; the limit and the supremum over policies commute. This variant is not needed for the sector-restricted conclusion above and does not assert attainment for the unbounded limiting payoff.

## Exact independent arithmetic control

The following control enumerates latent two-branch histories and their vertex roundings; its payoff also uses a discontinuous budget indicator. It checks each leaf's exact conditional weighted mean and conditional Jensen inequality, including 12,096 latent paths and 945,644 rounded paths. The check uses only exact, small integers and does not replace the probabilistic proof.

```js
let seed=17, paths=0, active=0, strict=0, rounded=0;
function rnd(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k}
function simplex(d){let x=Array(d).fill(0);for(let j=0;j<4;j++)x[rnd(d)]++;return x}
function check(d,n){
 function latent(t,B,A,U){
  if(t<n){let x0=simplex(d),x1=simplex(d),a=A.map((v,j)=>v+x0[j]+x1[j]);latent(t+1,B.map((v,j)=>v+x0[j]),a,[...U,x0]);latent(t+1,B.map((v,j)=>v+x1[j]),a,[...U,x1]);return}
  let den=4**n, W=A[0]%3===0 ? 0 : 1+A[d-1]%5, D=0, J=0, M=Array(d).fill(0);
  let phi=C=>W*C.reduce((v,x,j)=>v+((j+1)*x-A[j])**2,0);
  function round(t,C,w){
   if(t===n){D+=w;J+=w*phi(C);for(let j=0;j<d;j++)M[j]+=w*C[j];rounded++;return;}
   for(let j=0;j<d;j++)if(U[t][j]){C[j]+=4;round(t+1,C,w*U[t][j]);C[j]-=4;}
  }
  round(0,Array(d).fill(0),1);
  if(D!==den||M.some((x,j)=>x!==B[j]*den)||J<den*phi(B))throw Error("exact control failed");
  paths++;active+=W>0;strict+=J>den*phi(B);
 }
 latent(0,Array(d).fill(0),Array(d).fill(0),[]);
}
for(let d of [2,3])for(let n=1;n<=6;n++)for(let u=0;u<48;u++)check(d,n);
console.log({paths,active,strict,rounded});
```
