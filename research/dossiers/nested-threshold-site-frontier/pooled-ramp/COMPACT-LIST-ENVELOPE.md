# Compact Byzantine envelope with one whole-ciphertext key check

**Conditional result and explicit tradeoff.** The [same 160-slot,
130-site pooled code](RAMP.md) can tolerate arbitrary replies from
the same worst-case physical fault union (eight sites with no wholly
lost credential domain, six with one), **without any per-slot
commitment or encrypted opening**. Replace the previous 23,040
bytes of per-slot commitment/opening material by one outer key-check
token. The price is a potentially enormous deterministic candidate
search. This is a bandwidth-oriented research alternative, not a
fast implementation or production recommendation. No new KEM or
end-to-end Lean guarantee.

Robust sharing via candidate lists is an existing idea. See
[Robust Computational Secret Sharing](https://www.cs.ucdavis.edu/~rogaway/papers/rcss.html)
for why one must state the authentication assumption carefully.
Our new parts are the exact physical mask enumerator for this code,
its rank-one-moment shortcut, a matching local ambiguity example,
and the scoped adaptive active-envelope hybrid. For committing
authenticated encryption see [RFC 9771](https://www.rfc-editor.org/info/rfc9771/)
and [Bellare–Hoang's succinct commitment work](https://opencryptology.org/2024/875).
We do not infer key commitment from IND-CPA, INT-CTXT, or any
particular standardized AEAD by default.

## 1. One signed token instead of 160 share commitments

Retain the [active envelope](ACTIVE-ENVELOPE.md), including its
fresh signature verification key binding and its 32-byte ramp
shares wrapped individually under independent site KEM keys.
Assume an outer symmetric interface with both of these properties:

* Nonce-respecting confidentiality for two encryptions under one
  uniformly random key, including an empty-message first query.
* A key-check token made by sealing the empty string on nonce 0
  and canonical label (suite, roster, vk, token purpose). It is
  computationally infeasible for a QPT adversary to give two
  distinct keys under which the **same** token opens successfully
  at this nonce and label. Require this chosen-key, decryption
  property directly. Ordinary authentication alone is insufficient.
  An encryption-committing definition is enough only if successful
  decryption canonically reencrypts to the same token.

The actual payload uses nonce 1 and the distinct payload-purpose
label under the same S. Include both outputs in the canonical signed
body. Candidate keys are tested by opening only the short token,
not the whole data ciphertext. Once there is exactly one distinct
passing key, open the payload once, returning plaintext or generic
failure. Reject if different candidate keys pass. Implementations
would have to address timing etc. separately: the oracle considered
here exposes only final plaintext/failure, not candidate lists,
partial decryptions, loop counts or diagnostic strings.

Use the earlier trusted decoder and honest-private/authenticated
reply model; a controlled endpoint may send any symbol or withhold.
Keep passive exposures and active controls within the witness
policy for confidentiality. Let E be the known physical loss set,
and D the optionally unavailable whole credential domain, before
testing suspect responses. The oracle may take a valid caller-chosen
mask; unsupported inputs fail. The exact challenge is forbidden
under **all** response overlays and masks. Correctness means honest
sender and actual bad/crashed-site union at most the advertised
fault budget. Availability against all 63 possible confidentiality
exposures withholding at once is not claimed.

## 2. Complete moderate-size stencils, potentially huge search

Set f=8 if no whole domain is absent and f=6 otherwise.
Enumerate all size f−|E| subsets of the remaining relevant
physical sites as candidate deletions. They include some superset
of the unknown faulty positions; arbitrary extra padding remains
within the already certified erasure budget. On each candidate
survivor set, pick an ordered deterministic reconstruction stencil.

Every such stencil can use two full 35-reply domains and one
34-reply domain. With one whole domain absent, at most one other
domain can lose six slots when physical loss count is six (two
rosters share only five sites). With no domain absent and eight
site losses, three domains each losing six would require 18
local losses, while at most 16 are possible. Thus at least two
domains retain full rank two in either model. Since total rank is
at least five by the [exact erasure frontier](BYZANTINE-ENVELOPE.md),
a third supplies the remaining row. Some stencil uses only
authentic replies and reconstructs S. All other stencils can
produce arbitrary candidate keys, but a distinct passing key
would violate key commitment: a reduction knows the original
honest S and can exhibit both accepted keys. This argument
does not assume independence between bad candidate keys and S,
and does not divide the correctness term by the topology floor.

There are at most choose(105,6)=1,609,344,100 mask trials in the
one-domain case: only 105 physical sites carry a surviving roster
slot. Without a lost domain the worst bound is
choose(130,8)=1,624,177,854,000. Known erasures reduce the count.
These bounds are not practical latency promises. They are
polynomial for this fixed fault budget and fixed code. An outside
service supplying stalls, delayed replies or arbitrary extra
network loss is out of scope.

## 3. Seven moments per domain make a stencil cheap

At a roster take its public evaluation set X of 40 points, and let
Q_A(x)=product_(a in A)(x−a) for any subset A. Given a received
vector y over X (with arbitrary zero placeholders for the already
absent slots), precompute once
```
 M_h = Σ_(x_j in X) y_j x_j^h / Q_X'(x_j),    h=0,…,6.
```
For a selected subset I and complement T=X\I, use the identity
```
   Σ_(x_j in I) (y_j x_j^h / Q_I'(x_j))
          = Σ_a [x^a]Q_T · M_(a+h).
```
It follows from Q_X=Q_I Q_T and Q_T vanishing at all omitted
points. This identity holds for arbitrary replies, not only
a committed polynomial.

For 35 samples, |T|=5. The two leading coefficients of their
degree-at-most-34 interpolant are b=the expression for h=0
and a=the expression for h=1 minus (Σ_I x_j)b, by the usual
Lagrange basis. For 34 samples, |T|=6; the leading coefficient
of their degree-at-most-33 interpolant is the expression
for h=0. On honest data that value is a+(Σ_I x_j)b:
subtract bQ_I from the true polynomial and compare X^33.
Thus each stencil uses degree-five/six products and short
dot products rather than a new 34- or 35-point interpolation.
The rank-one row parameter Σ_I x_j lies in GF(2^8).
Precompute the final five-row linear secret recovery vector
for each choice of two full domains, one partial domain,
and this 8-bit parameter, at most 12×256 choices. Actual
stencil assembly does no field division. Each stencil still
needs its own key check in the worst case.

## 4. A local obstacle to a much shorter blind list

Lose one domain, and suppose two other domain polynomials
are even given completely and correctly. Their four row values
leave one global free parameter, S. At the remaining domain,
a choice I of 34 replies determines one extra row and hence
exactly one S. Viewed as a function of the 40 received symbols,
this candidate is affine and its coefficient at every selected
position is nonzero. Indeed the leading interpolation weights
1/Q_I'(x_j) are nonzero, and Moore independence makes the
coefficient converting the extra row into S nonzero.

Different 34-sets give different supports, hence distinct affine
functions. A generic 40-symbol vector makes their outputs all
different: every collision is a proper affine hyperplane, and
their number is less than the field size 2^256. For each such
I, its 34 symbols can be the authentic ones for the corresponding
S; the other six A-rank positions may all be Byzantine. Other
colocated credentials at those six physical sites can reply
honestly, so these are legal physical cut patterns. Therefore
there can be choose(40,6)=3,838,380 distinct legal secrets
consistent with the same received **symbol vector** and two known
polynomials, before checking the token. This is an exact list
size in that subproblem, not a lower bound on all algorithms using
the cryptographic token or the ciphertext's other information.
An unstructured validation oracle with a single correct candidate
cannot promise fewer tests than the size of its list in the
worst case, up to the last-element inference convention.

## 5. Confidentiality and wire comparison

The active witness proof still applies. Same-vk variants are
removed before witness thinning. The trusted simulator can
compute the full deterministic list and test arbitrary candidates
in each decoder query, forwarding the appropriate nonchallenge
KEM operations and suppressing cross-label witness-capsule
openings just as before. After dummy replacement, the genuine
outside-witness shares are independent of S. Candidate testing on
other ciphertexts uses their own computed candidates, so the
simulator need not know the outer challenge key. It requests the
empty-message token and the payload challenge under that key at
two distinct nonces. This is the only material change to the
previous confidentiality hybrid: replace its one-use outer
confidentiality term by the two-query one. No extra factor for
the number of candidates is needed in the proof loss, although
the reduction's running time increases with that count. Wrong-key
token acceptance is paid as a separate correctness guarantee
for honest senders, not as ordinary AEAD integrity.

At the same illustrative ML-KEM-768/32-byte symbol/16-byte inner
tag sizes the slot records stay at 181,760 bytes. Add one short
outer token and the existing outer signature/metadata, rather than
204,800 slot bytes and a per-suite matrix for the prior alternative.
The token size and exact committing assumptions depend on the
chosen suite and have not been validated for a production primitive.
This does not beat the wire size or performance of ordinary
single-recipient standardized encryption; it offers a different
point on the Byzantine recovery bandwidth/runtime tradeoff.

Finite replay: 20,000 exact interpolation checks and integer
candidate counts. These are not implementation security tests,
Lean verification, independent review, or evidence of priority.
```js
const p=101, mod=x=>((x%p)+p)%p;
const inv=x=>{x=mod(x);for(let j=1;j<p;j++)if(x*j%p===1)return j;throw Error("inv")};
const x=Array.from({length:40},(_,i)=>i+1);
const dx=x.map((v,j)=>inv(x.reduce((a,u,i)=>i===j?a:mod(a*(v-u)),1)));
let seed=77293,checks=0;
const f=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n};
const value=(c,x)=>c.reduceRight((a,t)=>mod(a*x+t),0);
for(let it=0;it<100;it++){
 const poly=Array.from({length:35},()=>f(p)),y=x.map(v=>value(poly,v));
 const pow=(x,h)=>{let t=1;for(let j=0;j<h;j++)t=mod(t*x);return t};
 const M=Array.from({length:7},(_,h)=>x.reduce((a,v,j)=>mod(a+y[j]*dx[j]*pow(v,h)),0));
 for(let n of [5,6])for(let trial=0;trial<100;trial++){
   const T=new Set();while(T.size<n)T.add(f(40));
   let q=[1];
   for(let ix of T){
     const k=Array(q.length+1).fill(0);
     q.forEach((z,j)=>{k[j]=mod(k[j]-x[ix]*z);k[j+1]=mod(k[j+1]+z);});q=k;
   }
   const dot=h=>q.reduce((a,z,i)=>mod(a+z*M[i+h]),0);
   const sum=x.reduce((s,z,i)=>mod(s+(T.has(i)?0:z)),0);
   if(n===5&&(dot(0)!==poly[34]||mod(dot(1)-sum*dot(0))!==poly[33]))throw Error("full");
   if(n===6&&dot(0)!==mod(poly[33]+sum*poly[34]))throw Error("partial");
   checks++;
 }
}
const C=(n,k)=>{let a=1n;for(let i=1n;i<=BigInt(k);i++)a=a*(BigInt(n)+1n-i)/i;return a;};
if(C(40,6)!==3838380n||C(105,6)!==1609344100n||C(130,8)!==1624177854000n)throw Error("count");
console.log({checks});
```
