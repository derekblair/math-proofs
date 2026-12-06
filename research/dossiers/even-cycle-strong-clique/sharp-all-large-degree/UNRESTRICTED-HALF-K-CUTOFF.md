# The unrestricted half-K sufficient cutoff

**Written theorem, not yet Lean-verified.** For every K=k−1≥200,
the exact strong-clique maximum in finite C_(2k)-free graphs of
degree cap Δ is (2k−1)(Δ−k+1) when
```
                          Δ ≥ 7K−floor(K/2)+1.
```
There is no upper bound assumed on the missing-core degrees and
no matching-size premise. This closes the earlier gap at the
half-K target. It does not show that this is the lowest degree
cutoff or prove the original conjectured formula at all degrees.

Use the prior decomposition with n=2K+1, q heavy roots and
l=n−q deficit slots. Let B be the graph of missing ambient pairs
between these roots, b=e(B), and t the maximum number of edges
of a linear forest of B. If q>k, B is P_(l+2)-free, 2b≤ql,
and each missing pair can be lifted using one of at least k
common free neighbors. Each heavy root has a separate matched mate.
The all-heavy, single-deficit, and few-root cases use the previous
proofs. For l<40, q≥2l+18 and the [component-port result](FOREST-COMPONENT-PORT-CUTOFF.md)
already gives the half-K threshold. For the new middle window assume
l≥40, 5l<4K and q>k. Thus q≥3l/2+1 and l+6≤k.

## A one-unit edit using an entire spare component

In a maximum missing linear forest, including its singleton
components, any endpoints of distinct components are ordinarily
adjacent: a missing edge there would concatenate two of the
paths to increase the forest. Think of a weighted cyclic root
order as having weight (root count)+(missing-step count).
A port join replaces an ordinary step by the four-edge path
through its two distinct heavy mates and the light port,
adding three to the ambient length.

For each unit of excess, one disjoint edit needs a nontrivial
unported component P, starting with a,b and ending at c,
and a spare unported component Q with chosen exit w.
The initial a–b step of P is missing. The edit is:
* If w–b is missing, place Q before P and delete a.
  The new missing step w–b replaces the lost missing step a–b,
  and one root is dropped: the weight falls by one.
* If w–b is ordinary, place a, then Q, then the rest of P.
  The join from a to Q is ordinary by the endpoint property,
  and w–b is ordinary by the case condition. The missing
  step a–b is lost with no root deletion: again weight falls by one.

In both cases the resulting block's free anchors are original
endpoints of consumed forest components. Distinct edits use
disjoint original components and join to any other retained
unmodified or port-joined block by ordinary steps. No
outside vertices must be chosen until the final weighted order
is fixed. For j units of excess, if at least j nontrivial
unported components remain, reserve j sources and use j separate
spares. Otherwise at least j unported singleton components
remain whenever there are at least 2j+1 unported components,
and one can just omit j singletons. The applications below
always leave several blocks after the edits.

## Bound the maximum forest and then the number of rich ports

If l+1≤t≤l+6, start from all forest components arranged with ordinary
joins and remove the excess j=t−(l+1) by the edit above.
There are q−t≥q−l−6≥15 components when l≥40.
The final order has weight q+l+1=2k and at most t≤k
missing steps, so it lifts. If t≥l+7, the previous
[removable-ear interpolation](FOREST-COMPONENT-PORT-CUTOFF.md)
works without the stronger q≥2l+18 premise: any chosen even ear
deletes at most six forest edges, and the low expectation is
<l+3 by 2q>3l+6. With no even ear use the same global parity
argument (q−1>l suffices for the low expectation).
Thus cycle exclusion forces t≤l.

Now put m=ceil((l+1−t)/3), j=t+3m−(l+1)∈{0,1,2}, and
p=t+2m. Call a light pair rich if one endpoint has at least
p+1 ambient mate contacts. As in the earlier component-port
proof, m rich pairs allow m disjoint port joins between
different original components. Indeed, if s is the number of
nontrivial paths, t−s roots are interiors, and the already
consumed 2(m−1) components contain at most 2(m−1)+s
eligible endpoints. Thus at least three contacts in distinct
unused components' endpoints are available at each step,
with at most two per component. Use two from different components.
After these joins at least q−t−2m≥q−l−2≥19 unported
original components remain, allowing j one-unit edits.
Now the cycle has the exact length 2k after lifting.
The number of missing steps never increased and is
at most t≤k, so a greedy choice of free neighbors suffices.
All ports, mates, and free neighbors are disjoint from
each other and from the heavy roots as required.
Therefore fewer than m light pairs are rich.

The existing augmentation bound gives a saving of at least
(l−m+1)(q−p) from the all-rich count, valid also with empty
padded slots. Put u=(2l+t)/3. This saving is at least
u(q−u−2), because l−m+1≥u, p≤u+2≤n−2, and q−u−2>0.
The full binomial ledger requires only
```
       b+choose(l,2) ≤ l(ceil(K/2)+1) + u(q−u−2)
```
at Δ≥7K−floor(K/2)+1. This is the same incidence identity
used in the earlier capped proof, retaining the actual
saving rather than replacing it by l floor(K/2).

## Pay the ledger using the actual forest bound

By [Ning–Wang, Theorem 1.5](https://arxiv.org/abs/1812.01047),
excluding a linear forest with t+1 edges gives
```
   b ≤ max{ choose(t+1,2),  tq/2 − t²/8 − t/4 + 1 }.
```
Specifically their second term is
choose(q,2)−choose(q−floor(t/2),2) plus either 0 or 1.
Using t/2 instead of floor(t/2) only increases this
quadratic since t≤l<q.

For either bound, compare it to
```
   l[(q+l−1)/4+1] + u(q−u−2) − choose(l,2).
```
Here (q+l−1)/4=K/2. Both differences are increasing in q:
the first has slope l/4+u, the second l/4+u−t/2>0.
Set q=3l/2+1. For the first bound the difference is concave
in t, with endpoint values 49l²/72+5l/6 (t=0) and l²/8
(t=l). For the second bound the derivative in t before
specializing q is −q/6−5/12−4l/9+t/36<0 on [0,l].
Its minimum at t=l and q=3l/2+1 is l/4−1≥0.
This pays the middle window without a degree cap.

Finally suppose 5l≥4K and q>k; here l<K. Put h=K−l.
Then l≥4h, q=(l+1)+2h, and by the [exact path Turán bound](https://doi.org/10.11650/TJM/8101),
```
  2b+2 ≤ l(l+1)+2h(2h−1)+2 ≤ l(K+2).
```
For the last inequality use l≥4h and l+2h−2≥0.
Thus the earlier density-only budget supplies the desired
upper bound also in this last window. The explicit attaining
hairy clique is unchanged.

The exact replay checked 35,569,760 middle-window terms,
44,890 tail terms and 5,000 local one-unit edits. These
checks are not Lean verification or independent review.
No priority claim.
```js
let n=0,tail=0,macros=0,seed=72017;
const f=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%m;};
const C=n=>n*(n-1)/2;
for(let K=200;K<=700;K++)for(let l=40;l<K;l++){
 const q=2*K+1-l;
 if(5*l>=4*K){
  const h=K-l;
  if(C(l+1)+C(2*h)+1>l*(Math.ceil(K/2)+1))throw Error("tail");
  tail++; continue;
 }
 for(let t=0;t<=l;t++){
  const m=Math.ceil((l+1-t)/3),j=t+3*m-l-1,p=t+2*m,a=Math.floor(t/2);
  const b=Math.max(C(t+1),C(q)-C(q-a)+(t%2));
  const save=(l-m+1)*(q-p);
  if(b+C(l)>l*(Math.ceil(K/2)+1)+save||q-t-2*m<2*j+3)throw Error("ports");
  n++;
 }
 for(let d=0;d<=5;d++)if(q-(l+1+d)<2*d+3)throw Error("high comp");
}
for(let it=0;it<5000;it++){
 const A=1+f(8),B=1+f(8),I=Array.from({length:A+1},(_,i)=>i),J=Array.from({length:B},(_,i)=>A+1+i);
 const w=J.at(-1),isMissing=f(2),missing=(x,y)=>Number((x<=A&&y<=A&&Math.abs(x-y)===1)||(x>A&&y>A&&Math.abs(x-y)===1)||(Math.min(x,y)===1&&Math.max(x,y)===w&&isMissing));
 const weight=P=>P.length+P.slice(1).reduce((s,x,i)=>s+missing(P[i],x),0);
 const old=[...J,...I],next=isMissing?[...J,...I.slice(1)]:[I[0],...J,...I.slice(1)];
 if(weight(old)-weight(next)!==1||new Set(next).size!==next.length||next.some(x=>!old.includes(x)))throw Error("macro");
 const oldE=new Set([I[0],I.at(-1),J[0],J.at(-1)]);
 if(!oldE.has(next[0])||!oldE.has(next.at(-1)))throw Error("anchor");
 macros++;
}
console.log({n,tail,macros});
```
