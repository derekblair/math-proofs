# Recursive contractions for exact Boolean pairwise counting

**Written refinement.** Exact unweighted Max Cut and Max-2-SAT, together
with the other Boolean two-body counting and polynomial-magnitude
optimization tasks in [the previous bound](DIGIT-FACTORED-PAIRWISE.md),
take deterministic O*(1.9706^N) time and polynomial workspace. The
strict exponent slack yields O(1.9706^N) on polynomial-size input.
No arbitrary binary additive-weight optimization, Lean verification,
independent review, or priority claim.

The key closure property is that *conditioning a signed swap
contraction leaves another pairwise partition problem*. This lets
us replace three enumerations by smaller instances of the prior
algorithm. It is not a circular runtime argument: use the already
proved prior solver at every inner call, without invoking this new
algorithm. By 4097/4183 < 49/50, on m Boolean variables its bound
is at most poly(input size) times 2^(49m/50). Put β=49/50 and
q=512. Continue to use the previous factor positions, digit
alphabet, M=q^t, auxiliary domain sizes E,F, and ℓ=2t positions.

## Three conditioned pairwise sums

**Factored left.** For fixed g,h,S,e, each bit of an unprimed
digit is a function of just one Boolean orientation (or a constant).
A local factor originally involved at most two bits, so after
substitution it is again at most pairwise, even if those bits
land on the same orientation. Put its orientation sign in a
unary factor. Solve on the ℓ−s free orientation bits, where
s=|S|. The factored right, as before, is computed by its digit
product for each f. The respective costs are
`E M^4 2^{−(ℓ−s)/50}` and `EF M^4 2^{s−ℓ}` per subset.

**Direct first sum.** Fix ab=x, c′d′=y, and f. The nonzero
tuples and signs are as in [Ameli–Mohrin–Nederlof, Lemma 4](https://arxiv.org/html/2611.24750v1#S2).
At the s swapped positions the outer values must agree, and
cd=a′b′ is a free q-valued digit. At the j unswapped positions
where x=y it is a free digit *except for* x, with a fixed −1
sign. Else cd=y and a′b′=x are forced. All bit substitutions
are constants or single bits of the free digits; the restricted
partition is still pairwise except that each of the j digits
forbids a single value. Expand those j restrictions one at a time
as (all digits) minus (digit fixed to the forbidden value). Each
summand is a conditioned pairwise problem again. With A=q^β the
sum of the call bounds is A^s (A+1)^j, by the binomial theorem.
The masks and calls are streamed. For any fixed f the total over
outer assignments is at most
```
(q A)^s [q(q−1) + q(A+1)]^(ℓ−s)
    = M^4 (A/q)^s (1+A/q)^(ℓ−s).
```
Indeed on a swapped position there are q agreeing pairs; on an
unswapped position the q(q−1) unequal pairs are forced, and the
q equal pairs pay A+1. An outer assignment with disagreement on S
need not be visited. Summing this over all subsets is bounded by
`M^4 (1+2A/q)^ℓ`, and the f loop contributes F.

**Direct second sum.** For each valid outer assignment the
sum over e is pairwise, since all other bits in factors of this
sum are constants. Its total cost is `E^β F M^4 q^(−s)`
per subset. The same ring arithmetic as in the previous proof
applies throughout: conditioning removes variables, but neither
duplicates factors inside a product nor increases their magnitude
or polynomial degree. Inclusion-exclusion and the inner solver add
at most exponentially many signed summands per intermediate value.
Thus coefficient bit sizes and space remain polynomial, including
the bounded depth of nested solver calls.

## Exact choice of widths

Use the factored branch when its main term is at most the
direct main term. In particular, it is used only if
2^(s−2t) ≤ q^(−s), so s≤t/5. The factored preliminary
terms cost at most `E M^4 2^{.904t}`: the earlier subset
count is less than 2^(.94t), and 2^(−(2t−s)/50)≤2^(−.036t).
The direct preliminary terms cost less than `F M^4 2^{2.936t}`
by A/q = 2^(−9/50) < .883 and 2·log₂(2.766)<2.936.

The two smaller main terms combined are at most
```
E F M^4 ∑_S (2^(s−2t))^(3/5) · (E^(−1/50) q^(−s))^(2/5)
  < E F M^4 · E^(−.008) · 2^(−.86t).
```
This uses min(u,v)≤u^(3/5)v^(2/5), and the same binomial
factor (9/8)^(2t) as the previous proof. In particular there
is no cost for the larger main term.

For t=1000u, take widths 9000u, 9000u, 9000u, 9000u,
3830u, 1795u, totaling 41625u. Put the bounded leftovers
in e. Relative to exhaustive 2^(41625u), the three terms
save respectively at least (.891t), (.894t), and (.89064t).
The time is therefore polynomial times 2^(40735u);
the strict target base and the elementary exponent comparisons
are certified below. The prior histogram and bit-fixing witness
reductions are unchanged.

## Exact differential and integer replay

The test below compares the restricted direct sum to its
inclusion-exclusion representation in 2,148,072 signed cases.
The arithmetic replay is not an end-to-end Lean proof.

```js
const need = (b) => { if (!b) throw Error("exact certificate failed"); };
need(4097 * 50 < 4183 * 49);
need(883n**50n * 2n**9n > 1000n**50n);
need(2766n**500n < 1000n**500n * 2n**734n);
need(9n**100n < 2n**317n);
need(19706n**41625n > 10000n**41625n * 2n**40735n);
const visit = (q,k,f,p=[]) => {
  if (k===0) { f(p); return; }
  for(let i=0;i<q;i++) visit(q,k-1,f,[...p,i]);
};
let trials=0;
for (const q of [2,4,8]) for (let ell=1;ell<=3;ell++)
for(let S=0;S<2**ell;S++) {
  visit(q,ell,x=>visit(q,ell,y=>{
    const free=[], exc=[], w=y.slice(), xp=x.slice();
    let sign=1, ok=true;
    for(let i=0;i<ell;i++){
      if((S>>i)&1){if(x[i]!==y[i])ok=false;free.push(i);}
      else if(x[i]===y[i]){free.push(i);exc.push(i);sign=-sign;}
    }
    const weight=(w,xp)=>{
      let v=1;
      for(let i=0;i<ell;i++){
        v*=((i+3*w[i]+7*xp[i]+x[i])%5)-2;
        for(let j=0;j<i;j++)v*=((i+j+2*w[i]+3*w[j])%5)-2;
      }
      return v;
    };
    let literal=0,split=0;
    if(ok){
      visit(q,free.length,z=>{
        free.forEach((i,j)=>{w[i]=xp[i]=z[j];});
        if(exc.every(i=>w[i]!==x[i]))literal+=sign*weight(w,xp);
      });
      for(let mask=0;mask<2**exc.length;mask++){
        const fixed=new Set();let sg=sign;
        for(let j=0;j<exc.length;j++)if((mask>>j)&1){
          const i=exc[j];fixed.add(i);w[i]=xp[i]=x[i];sg=-sg;
        }
        const other=free.filter(i=>!fixed.has(i));
        visit(q,other.length,z=>{
          other.forEach((i,j)=>{w[i]=xp[i]=z[j];});
          split+=sg*weight(w,xp);
        });
      }
    }
    need(literal===split);trials++;
  }));
}
console.log(JSON.stringify({trials}));
```
