# Three evaluations per slot via coupled pair polynomials

The [joint identity-aware position theorem](JOINT-IDENTITY-AWARE-FRONTIER.md) uses up to six field symbols per slot. The following correlated-polynomial design uses **three** and retains much of the additional all-online fault tolerance. The same 130-site and one-domain-plus-63 perfect-privacy policy applies. All three examples use the minimum logical slot count for their one-domain fault budget:

| Extra losses with one domain absent | Losses with all domains up | Logical slots | Evaluations per slot |
|--:|--:|--:|--:|
| 8 | 34 | 151 | 3 |
| 20 | 41 | 187 | 3 |
| 41 | 62 | 250 | 3 |

This is a written, exact-profile-checked construction. It uses a random public choice of evaluation points with a proved small bad-setup probability; no fixed points or efficient certificate checker for the random setup are provided. No active security, production or Lean result is claimed.

## Construction and perfect privacy

Use a characteristic-two field. Draw a uniform degree-at-most-63 polynomial P subject to P(0)=S, and independently four uniform degree-at-most-63 mask polynomials U_i. For each of the six pairs define
```
F_ij(X) = P(X) + U_i(X) + U_j(X).
```
Give each physical site its own distinct nonzero field point x. The slot of domain i at x contains the triple of polynomials F_ij evaluated at x for j≠i. Pair copies at a site are identical.

For privacy, condition on the entire star of polynomials F_gi for the exposed domain g, which are independently uniform even conditional on P and U_g. Every other polynomial satisfies F_ij=F_gi+F_gj+P. Thus the outside observations add at most 63 distinct evaluations of P, independent of its constant term by ordinary Shamir privacy. This remains true for adaptive physical-site exposure bounded by 63, since the likelihood of each fixed observation path is independent of S. This argument is exact with any chosen distinct nonzero points.

With one domain absent, each pair among the other three has at least 64 evaluations after f extra site losses by the earlier sharp pair geometry. Interpolate those three polynomials and sum them; the result is P.

## All-online interpolation

Consider the difference between two solutions with the same observed replies. Orient three coordinates Q_1,Q_2,Q_3 by taking the differences in F_01,F_02,F_03. Write V=(P,Q_1,Q_2,Q_3) for the difference polynomial vector. At a singleton of type i the observations require V(x) to lie in the line spanned by v_i:
```
v_0=(1,0,0,0), v_1=(1,0,1,1),
v_2=(1,1,0,1), v_3=(1,1,1,0).
```
At a surviving double site V(x)=0 since the two different lines have zero intersection. Every surviving site makes Q_1+Q_2+Q_3 vanish. There are at least 64 surviving sites for the examples, so this relation holds identically. Hence V has values in the three-dimensional space H={Q_1+Q_2+Q_3=0}. In H any three different v_i are independent: the first three are independent in characteristic two and their sum is the fourth.

If d≥64 double sites survive, V vanishes already. Otherwise factor out the d distinct double roots of V coordinatewise. The remaining H-valued vector polynomial has degree <L=64−d, and all singleton line constraints remain unchanged. It suffices that singleton sites can be packed into t blocks of three different types and y blocks of two different types, with 2t+y=L. The corresponding constraints have full rank for generic site evaluation labels:

- In a two-site block use one common specialized site value b. At b the two zero-intersection line constraints require the whole vector value to vanish.
- For a three-site block choose three distinct positions b+ε a_i near a common center b. If an affine vector polynomial A+aB at a_1,a_2,a_3 lies in three independent lines, all three values vanish. Indeed their Lagrange affine relation has all three coefficients nonzero, while the lines are independent. This forces A=B=0.
- Choose different centers for distinct blocks. Before specializing, select three constraints per pair and all six independent line constraints per triple. Use the Hermite interpolation coordinates: value at each pair center, and value and first derivative at each triple center. This is an invertible coefficient change because multiplicities sum to L. After substitution, divide columns for the first derivatives by ε. Entries involving other blocks' coordinates tend to zero: at a triple center all those basis polynomials vanish to order two, and at a pair center the specialized evaluation is zero. The leading blocks are exactly the invertible maps above. Thus the original determinant is a nonzero polynomial in the un-specialized singleton points. This argument uses formal expansion; it does not assign equal points in the actual scheme.

Over GF(2^256), choose the 130 public labels independently uniformly and reject zero or collisions. In the polynomial-degree argument, the reduced-system determinant for each fault class has total degree at most 3×64×63; it uses the singleton labels only. There are at most 2^130 exact physical fault subsets; also include the zero and collision predicates. The union bound and the polynomial zero bound give probability below 2^-111 for any bad setup, including zero/collisions before rejection. Thus good label sets exist. Given a good public assignment, interpolation is ordinary finite-field linear algebra and the stated correctness is exact. This is not a private-key security estimate, an efficient method to certify good labels, or timing data.

## Exact packing verifier

For fixed surviving counts s_i, choose t triples, of which b_i omit type i. Require sum b_i=t, and leftover counts r_i=s_i−t+b_i≥0. To pack y=L−2t pairs of distinct types from leftovers, the necessary and sufficient conditions are sum r_i≥2y and max r_i≤sum r_i−y. These follow from the maximum matching size in a complete multipartite graph, namely min(floor(sum r_i/2), sum r_i−max r_i); greedily pairing different largest remaining parts realizes that bound. Thus each b_i lies in the integer interval
```
max(0,t−s_i) ≤ b_i ≤ min(t,sum r_i−y−s_i+t),
and sum r_i = sum s_i−3t.
```
A sum of interval variables ranges over the full integer interval between the endpoint sums. The following stand-alone replay checks every grouped profile at the stated budgets. Checking exactly g erasures suffices by monotonicity. It also skips d≥64 where the polynomial already vanishes.

```js
const pack = function pack(L,x){for(let t=Math.min(Math.floor(L/2),Math.floor(x.reduce((a,b)=>a+b)/3));t>=0;t--){let y=L-2*t, sum=x.reduce((a,b)=>a+b)-3*t;if(sum<2*y)continue;const lower=x.map(v=>Math.max(0,t-v)),upper=x.map(v=>Math.min(t,sum-y-v+t));if(lower.some((v,i)=>v>upper[i]))continue;if(lower.reduce((a,b)=>a+b)<=t&&upper.reduce((a,b)=>a+b)>=t)return t}return -1};
for (const [g,D,initial,expected] of [
  [34,21,[27,27,27,28],71239],
  [41,57,[18,18,18,19],91645],
  [62,120,[2,2,3,3],86]
]) {
  let profiles=0;
  for (let d=Math.max(0,D-g); d<=Math.min(D,63); d++) {
    const B=g-(D-d);
    for(let i=0;i<=Math.min(B,initial[0]);i++)
      for(let j=0;j<=Math.min(B-i,initial[1]);j++)
        for(let k=0;k<=Math.min(B-i-j,initial[2]);k++) {
          const l=B-i-j-k;
          if(l>initial[3]) continue;
          const s=initial.map((n,h)=>n-[i,j,k,l][h]);
          if(pack(64-d,s)<0) throw Error(JSON.stringify({g,d,s}));
          profiles++;
        }
  }
  if(profiles!==expected) throw Error(JSON.stringify({g,profiles}));
}
```

## Matched raw size

Using three 32-byte symbols, one 1088-byte ML-KEM-768 capsule and one 16-byte tag per slot, the 151-slot 8/34 construction has 181,200 raw bytes before metadata and signatures. That is 4,131 fewer than the explicit earlier 163-slot 8/12 wide-star sizing, and 14,496 fewer than the 151-slot six-evaluation 8/38 design. The 38 guarantee is not claimed here. Independent proofreading, Lean verification, a matched active-security reduction and share-size lower bounds remain open.
