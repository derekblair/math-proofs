# The inward derivative cap for every tilt at intensity at least 512

**Status:** written analytic proof with an exact external interval certificate; not Lean-verified. This replaces the inward q≥300,000 threshold of the [uniform-mesh certificate](DERIVATIVE-INWARD-COMPACT.md) by q≥512. The outward result and the unrestricted conjecture are unchanged.

For X~Bin(n,p), 0<p≤1/2, q=np≥512 and any 0<a≤1, let M be Agrawal's one-sided binomial KL moment on the upper sign. Then 2a^(3/2) M'(1−a) ≤ 2/e. The reflected lower-sign statement also holds for p≥1/2. By the [inward tilt proof](DERIVATIVE-INWARD-TILT.md), it suffices to certify 1/4≤σ=an≤288 and 2^(-96)≤p≤1/2, as in the uniform-mesh certificate. In this window the proof below gives the strict bound 0.72.

## A weighted right-endpoint rule

For a mesh interval [l,r] of length δ, nonnegative continuous f of bounded variation, and w(x)=x^(-1/2), its right-endpoint contribution δw(r)f(r) exceeds ∫w f by at most

    ∫_[l,r] (∫_l^t w(x) dx) dVar⁺f(t).

Indeed δw(r)≤∫w and f(r)−f(x) is at most the positive variation on [x,r]. Integrate and reverse the nonnegative integrals. At a variation point t the inner mass is at most both 2sqrt(δ) and 2δ/sqrt(t), using 2(t−l)/(sqrt(t)+sqrt(l)). The latter can be much sharper away from the singular endpoint. The bound is valid with a fractional final cell omitted on the discrete side.

Write F(z)=z exp(−z), G(r)=F(σ KL(r||p)) if r≥p and zero otherwise. As in the uniform-mesh proof, Stirling followed by y=2r or y=2(1−r) represents the two interior lattice halves as right sums for f(y)=G(r(y))h(y) with h(y)=(1−y/2)^(-1/2). Their common factor is sqrt(σ/π), and δ=2/n. Allow double counting the midpoint in an upper bound. G is unimodal in either traversal; the total positive variation of f is at most V=(2sqrt(2)−1)/e.

On the lower half, variation is supported on y≥2p, as G is zero below. The resulting lattice excess before the common factor is at most V·min(2sqrt(δ),2δ/sqrt(2p)).

On the upper half, choose any cutoff Y∈(0,1). For y≤Y, the quantity g=G(r(y)) is bounded by C(σ KL(1−Y/2||p)), where C(z) is 1/e when z≤1 and z exp(−z) otherwise. This follows from increasing KL on r≥p and decreasing F beyond 1. There h lies in [1,h(Y)] and increases. The product positive variation on that segment is at most (2h(Y)−1)C, by bounding the positive variation of g by its supremum and adding the contribution from h. On y≥Y use V. Thus the upper lattice excess is bounded by the minimum of the global 2sqrt(δ)V and the following quantity, for any Y:

    2sqrt(δ)(2h(Y)−1) C(σ KL(1−Y/2||p)) + (2δ/sqrt(Y))V.

These variation comparisons split the integration against the variation measure itself, so Y need not be a mesh boundary. The all-success atom is at most 2sqrt(σ/n) C(σ log(1/p)); the zero atom is not on the inward sign.

## Exact replay including the finite-n error

For each parameter box [pₗ,pᵤ]×[σₗ,σᵤ], δ≤2pᵤ/512. Use pₗ in the lower support comparison, pᵤ and σₗ in the decreasing tail caps, and σᵤ in outside scale factors. Try Y=2^(-j), j=1,…,7, plus the global bound. The continuous integral uses the mean-moving coordinates and both exact square-root weights of the uniform-mesh certificate. The code below adds the worst-case finite-n excess and endpoint mass **before** testing each box. The displayed approximation is diagnostic, not used in the proof comparisons.

The rational constants use π>157/50, e>2718/1000, and 2sqrt(2)−1<183/100 (square 283/200). The analytic comparison 0.72<2/e uses e<2.72. The expected result is 123,120 boxes, maximum diagnostic enclosure about 0.711247.

```javascript
console.log((() => {
const S=1n<<40n,N=128n,C=2n*N*N,B=1024n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b), ce=(a,b)=>-fl(-a,b);
function log12(P,Q){if(P<Q||P>2n*Q)throw 'log range';let A=P-Q,C=P+Q,an=A,cn=C,t=0n;
 for(let j=0n;j<16n;j++){t+=2n*S*an/((2n*j+1n)*cn);an*=A*A;cn*=C*C;}
 if(18n*S*an>=264n*cn)throw 'remainder';return[t,t+17n];}
const L2=log12(2n,1n);
function logI(P,Q){let s=0n;while(P<Q){P*=2n;s--;}while(P>2n*Q){Q*=2n;s++;}
 const [l,u]=log12(P,Q);return s>=0n?[l+s*L2[0],u+s*L2[1]]:[l+s*L2[1],u+s*L2[0]];}
function sqrt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
const p=[];for(let k=96n;k>=2n;k--)for(let j=0n;j<8n;j++)p.push([8n+j,8n*(1n<<k)]);p.push([1n,2n]);
const sig=[];for(let k=-2n;k<=7n;k++)for(let j=0n;j<16n;j++)
 sig.push(k<0n?[16n+j,16n*(1n<<(-k))]:[(16n+j)*(1n<<k),16n]);
sig.push([256n,1n],[272n,1n],[288n,1n]);
const cs=[...new Set(Array.from({length:Number(N)+1},(_,i)=>{const k=BigInt(i);return[k*k,C-k*k];}).flat())];
const logOther=new Map(cs.map(c=>[c,c===C?[0n,0n]:logI(C-c,C)]));
function d(p,c){const [P,D]=p;const R=P*C+(D-P)*c,T=D*C;
 if(c===0n)return [0n,0n];
 const [l,u]=logI(R,P*C),[v,w]=logOther.get(c);
 let a=fl(R*l+(T-R)*v,T), b=ce(R*u+(T-R)*w,T);
 return[a<0n?0n:a,b];}
const E=ce(S*(2n*B*B-2n*B+1n),2n*B*B),FT=[];let x=S;
for(let j=0n;j<=32n*B;j++){FT.push(ce(j*x,B));x=ce(x*E,S);}
const peak=ce(1000n*S,2718n);
const QMIN=512n, V=ce(183n*1000n*S,100n*2718n);
function su(a,b){return sqrt(S*S*a/b)+1n}
function sd(a,b){return sqrt(S*S*a/b)}
function mul(a,b){return ce(a*b,S)}
function cap(L){return L>=32n*S?FT[Number(32n*B)]:L>=S?FT[Number(fl(L*B,S))]:peak}
const cutoffs=Array.from({length:7},(_,i)=>1n<<BigInt(i+1));
function dFixed(P,D,A,T){
 const [l,u]=logI(A*D,T*P);
 const [v,w]=logI((T-A)*D,T*(D-P));
 return fl(A*l+(T-A)*v,T);
}
let max=0,arg=null,checks=0;let first=new Map(cs.map(c=>[c,d(p[0],c)]));
for(let i=0;i<p.length-1;i++){
 const next=new Map(cs.map(c=>[c,d(p[i+1],c)]));const [P,D]=p[i], [P2,D2]=p[i+1];const row=[];
 const dn=2n*P2,dd=QMIN*D2, M=2n*su(dn,dd), rp=sd(2n*P,D);
 const L=mul(rp>0n?(M<ce(2n*dn*S*S,dd*rp)?M:ce(2n*dn*S*S,dd*rp)):M,V);
 const atomLog=logI(D2,P2)[0];
 const cuts=cutoffs.map(J=>[2n*su(2n*J,2n*J-1n)-S, dFixed(P2,D2,2n*J-1n,2n*J),mul(ce(2n*dn*S*S,dd*sd(1n,J)),V)]);
 for(let k=0n;k<N;k++){const l=k*k,h=(k+1n)*(k+1n);
  let num=(D-P)*h*C,den=(P*C+(D-P)*h)*(C-h);
  row.push([next.get(l)[0],first.get(h)[1],sqrt(S*S*num/den)+1n]);
  num=(D-P)*C;den=P*C+(D-P)*(C-h);
  row.push([next.get(C-h)[0],first.get(C-l)[1],sqrt(S*S*num/den)+1n]);}
 for(let j=0;j<sig.length-1;j++){let sum=0n;const [a,b]=sig[j],[c,d]=sig[j+1];
  for(const [l,h,w] of row){const L=fl(a*l,b),H=ce(c*h,d);
   const f=L>=32n*S?FT[Number(32n*B)]:L>=S?FT[Number(fl(L*B,S))]:H<=S?FT[Number(ce(H*B,S))]:peak;
   sum+=ce(f*w,S);
  }
  const root=su(50n*c,157n*d);
  let R=mul(M,V);
  for(const [h,kl,tail] of cuts){
   const m=mul(M,mul(h,cap(fl(a*kl,b))))+tail;
   if(m<R)R=m;
  }
  const atom=mul(2n*su(c*P2,d*D2*QMIN),cap(fl(a*atomLog,b)));
  const tot=ce(2n*root*sum,N*S)+mul(root,L+R)+atom;
  if(100n*tot>=72n*S)throw 'failed '+i+' '+j;
  let ap=Number(tot)/Number(S);
  if(ap>max){max=ap;arg=[i,j];}checks++;
 }
 first=next;
}
return {checks,max,arg};
})());
```
