# Two evaluations attain the generic coupled-polynomial limit

On the [optimal slot placements](IDENTITY-AWARE-OUTAGE-FRONTIER.md) with 130 sites, recover after one domain outage and f additional site losses, with perfect privacy against one domain and any 63 sites. The [three-evaluation construction](COUPLED-POLYNOMIAL-RECOVERY.md) can be replaced by **two** evaluations per slot, across the entire range f=0,…,41, while also attaining all-online tolerance
```
g = 33        for f=0,1;
g = max(34,f+21) for 2≤f≤41.
```
The all-online bound is **generic sharp for this polynomial code and the balanced minimal-slot placements**, not a lower bound for other two-symbol schemes or special evaluation points. The wider [unrestricted joint position theorem](JOINT-IDENTITY-AWARE-FRONTIER.md) permits larger all-online tolerances, using up to six symbols in the provided construction.

At f=8 this gives **151 slots, 8/34 fault budgets**, and 176,368 raw slot bytes (two 32-byte field elements, an ML-KEM-768 ciphertext of 1088 bytes and a 16-byte framing tag). The earlier 163-slot explicit 8/12 design used 185,331 matched raw bytes. The six-symbol 151-slot 8/38 design uses 195,696 raw bytes. These are sizing calculations, not performance or active-security results.

## Remove the common polynomial

Over a characteristic-two field take P uniformly among polynomials of degree at most 63 with P(0)=S and take independent uniform polynomials A,B of degree at most 63. The six edges now carry
```
F01=A,   F02=B,   F03=A+B,
F12=P+A+B, F13=P+B, F23=P+A.
```
Every star sums to zero and every triangle sums to P. At a domain i slot send any fixed two of its three incident evaluations at the public physical point x. The third is their sum. This preserves the independent pair-union interpolation on one domain outage, and preserves all linear constraints from the prior design on all-online recovery. Two star polynomials are independent uniform given P: at each g, their A,B coefficient rows form an invertible 2×2 matrix. Grant that entire star to the attacker; every nonstar evaluation is then a known quantity plus P(x), giving at most 63 distinct P evaluations and perfect privacy.

The homogeneous all-online system directly has three coordinate polynomials (P,A,B), of degree <64, with singleton allowable lines spanned by (1,0,0),(1,0,1),(1,1,0),(1,1,1). Any three are independent in characteristic two. A double site forces all three polynomial values to zero. After d surviving doubles are factored out, singleton groups use exactly the pair and triple Hermite blocks proved in the previous construction, with degree dimension L=64−d. The same bound below 2^-111 for bad random public interpolation setup applies. No explicit certified label set supplied.

## Sharp generic ceiling

Suppose g is one beyond the claimed value, for f≥2. Erase double sites first then singleton sites, keeping d=max(0,C−g) doubles and s=130−g−d singleton sites, where C=M−130=3f−3. The homogeneous degree dimension after factoring double roots is 3(64−d), while singleton equations number at most 2s. The proposed g is the largest budget satisfying 2s≥3(64−d); at the next budget the inequality fails (for f≤13, use g=35; for f≥14, g=f+22).

To turn rank deficit into genuine secret ambiguity **generically**, work over the rational function field K in the 130 site labels over GF(2). The deficit yields a nonzero polynomial vector in the observation kernel for this fixed erasure mask. Its P coordinate cannot be identically zero: if it were, the line conditions force the entire vector to vanish at every surviving singleton, and it already vanishes at every surviving double, at least 64 distinct points in total. Now suppose every kernel vector over K had P(0)=0. Adjoin an independent variable z and replace every site label x by x+z, an automorphism fixing z. The same conclusion must hold after substitution, since kernel containment is preserved by field extension and this coordinate automorphism. But translating the given polynomial vector by z preserves the observation constraints for the translated labels and gives P(z)≠0 at the origin, a contradiction. Thus generically P(0) is not determined by this erasure pattern. This is an algebraic generic statement, not an impossibility for every specially correlated label set or other protocol. At f=0,1 the general joint position lower bound excludes g=34 already.

## Exhaustive grouped feasibility

At the stated admissible g, the prior pair/triple packing test succeeds on every grouped singleton deletion profile. There are 1,895,147 nontrivial profiles across all 42 f values. The replay includes d≤63 only; above that all polynomials already vanish at 64 surviving double sites. Checking exactly g losses suffices by monotonicity. The arithmetic test is exact but not Lean certified.

```js
const pack = function pack(L,x){for(let t=Math.min(Math.floor(L/2),Math.floor(x.reduce((a,b)=>a+b)/3));t>=0;t--){let y=L-2*t, sum=x.reduce((a,b)=>a+b)-3*t;if(sum<2*y)continue;const lower=x.map(v=>Math.max(0,t-v)),upper=x.map(v=>Math.min(t,sum-y-v+t));if(lower.some((v,i)=>v>upper[i]))continue;if(lower.reduce((a,b)=>a+b)<=t&&upper.reduce((a,b)=>a+b)>=t)return t}return -1};
let total=0;
for (let f=0; f<=41; f++) {
  const M=f===0?130:f===1?131:127+3*f;
  const g=f<2?33:Math.max(34,f+21), D=M-130;
  const init=f===0?[33,33,32,32]:f===1?[32,32,33,32]:
    Array.from({length:4},(_,i)=>65-Math.floor(M/4)-(i<M%4?1:0));
  for(let d=Math.max(0,D-g);d<=Math.min(D,63);d++) {
    const B=g-D+d;
    for(let a=0;a<=Math.min(B,init[0]);a++)
      for(let b=0;b<=Math.min(B-a,init[1]);b++)
        for(let c=0;c<=Math.min(B-a-b,init[2]);c++){
          const e=B-a-b-c;
          if(e>init[3])continue;
          const s=init.map((n,i)=>n-[a,b,c,e][i]);
          if(pack(64-d,s)<0)throw Error(JSON.stringify({f,g,d,s}));
          total++;
        }
  }
}
if(total!==1895147)throw Error(total);
```

The exact geometry and per-slot byte comparison are separate from computational exposure of encrypted shares or malicious endpoint replies. No new KEM, production, priority, independent review or Lean claim.
