# Sharp derivative bound for both signs from sample size 1024

**Status:** written proof and exact external interval arithmetic, not Lean-verified. For n≥1024, both signed sharp binomial derivative bounds hold for every p and a. This lowers the [previous finite-order reduction](DERIVATIVE-FINITE-ORDER-REDUCTION.md) from 2^20. The only unresolved domain is the inward sign for n<1024, exp(−34)≤q≤n/2, and 1/(16n)≤a≤1.

Reflect to p≤1/2 and the inward upper sign, write q=np and σ=an. The [outward theorem](DERIVATIVE-OUTWARD-UNIVERSAL.md) covers the other sign. For n≥1024 and σ≤1/4, use sqrt(a)S≤sqrt(σ)(1/16+5/3)<1 from the all-support self-mode sum S. It suffices to prove the following three branches.

## 1. Central σ, uniform finite-n mesh

When p≤1/4 use σ∈[1/4,64]; when p≥1/4 use σ∈[1/4,320]. If p<2^(-96), the former interval holds by the [very small p bound](DERIVATIVE-INWARD-TILT.md), since 2^(-96)<exp(−64). Otherwise reuse the [local mesh comparison](DERIVATIVE-INWARD-LOCAL-MESH.md), but use δ≤2/1024 and atom factor ≤2sqrt(σ/1024) independent of q. The code below encloses the exact integral, mesh and atom together strictly below 0.73 for all 97,568 boxes. The grid has p=1/4 and σ=64 as exact breakpoints, so omitted high-σ boxes in p≤1/4 create no gap.

## 2. High σ and p≥1/4

For σ≥320, clip the logit coordinate at 1. As in [the initial inward bound](DERIVATIVE-INWARD-TILT.md), the continuous integral is <0.6, the normalized mesh error is at most 4/sqrt(π e q)<0.086 (q≥256), and the cutoff score is z≥(13/400)σ. The far side is bounded by 2sqrt(σ)(1/16+5/3)((13/400)σ)exp(−(13/400)σ). This decreases for σ≥320. Use sqrt(320)<18 and exp(52/5)>32000 there to get <0.021. Total: <0.707.

## 3. High σ and p≤1/4

Now σ≥64. If q/a≥3, use the [midpoint proof](DERIVATIVE-POISSON-INWARD.md), since n≥12 and z=aD(n/2)≥σ/7. Otherwise a≥q/3 and q≤3. For q≤1/192, reuse the [tiny-intensity estimate](DERIVATIVE-FINITE-ORDER-REDUCTION.md) up to k≤n/32, giving <0.726. For k>n/32, k/q>32·192>3^7, so the Poisson score, hence the binomial score, exceeds 6k. Thus the far normalized contribution is at most (14/3)sqrt(σ)(6σ/32)exp(−6σ/32), decreasing for σ≥64. At 64 it is <0.004 (use e>27/10), giving a total below 0.73.

For q∈[1/192,3] and a≥q/3, check k<768 with the exact [finite-prefix scheme](DERIVATIVE-FINITE-ORDER-REDUCTION.md) using N=1024. The upper Poisson correction is k²/[2(N−k)] and the Stirling mass envelope is `[2π k(1−k/N)]^(-1/2)`. It gives a normalized prefix bound <0.56. For k≥768, the function q(log(k/q)−1) increases for q≤3, so

    aD_bin(k) ≥ (k/3) q(log(k/q)−1)
              ≥ (k/576)(log(192k)−1)
              > (43/2304)k.

The last bound uses log(192·768)>47/4. With F(z)≤(2/e)exp(−z/2) and fitted mass ≤1, the normalized tail is at most (4/e)exp(−43·768/4608)/(1−exp(−43/4608)). This is <(3/2)·109/1080<0.152: use exp(7)>1080, 43·768/4608>7, and 1/(1−exp(−43/4608))≤1+4608/43<109. Total: <0.712. Scalar exponential checks can use the positive Taylor sums through degrees 24 and 28 for exp(7) and exp(52/5); log(192·768)>47/4 follows by raising e<272/100 to the 47th power and comparing with (192·768)^4. All displayed strict caps are below 2/e.

## Portable exact replays

The first replay checks branch 1 and returns 97,568 boxes (diagnostic upper maximum about 0.711247). The second checks the sparse prefix for branch 3 and returns 9,737 boxes (diagnostic upper maximum about 0.486925). All accept/reject comparisons are exact and fixed-point; the inexact diagnostic values are not evidence of acceptance. See the referenced proofs for positive atanh series, exp recurrence and square-root details. The second replay uses the same exact integer and power-of-two division bounds as the earlier finite-prefix scheme.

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
sig.push([256n,1n],[272n,1n],[288n,1n],[304n,1n],[320n,1n]);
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
const QMIN=1024n, V=ce(183n*1000n*S,100n*2718n);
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
 const dn=2n,dd=QMIN, M=2n*su(dn,dd), rp=sd(2n*P,D);
 const L=mul(rp>0n?(M<ce(2n*dn*S*S,dd*rp)?M:ce(2n*dn*S*S,dd*rp)):M,V);
 const atomLog=logI(D2,P2)[0];
 const cuts=cutoffs.map(J=>[2n*su(2n*J,2n*J-1n)-S, dFixed(P2,D2,2n*J-1n,2n*J),mul(ce(2n*dn*S*S,dd*sd(1n,J)),V)]);
 for(let k=0n;k<N;k++){const l=k*k,h=(k+1n)*(k+1n);
  let num=(D-P)*h*C,den=(P*C+(D-P)*h)*(C-h);
  row.push([next.get(l)[0],first.get(h)[1],sqrt(S*S*num/den)+1n]);
  num=(D-P)*C;den=P*C+(D-P)*(C-h);
  row.push([next.get(C-h)[0],first.get(C-l)[1],sqrt(S*S*num/den)+1n]);}
 for(let j=0;j<sig.length-1;j++){let sum=0n;const [a,b]=sig[j],[c,d]=sig[j+1]; if(4n*P2<=D2 && a>=64n*b) continue;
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
  const atom=mul(2n*su(c,d*QMIN),cap(fl(a*atomLog,b)));
  const tot=ce(2n*root*sum,N*S)+mul(root,L+R)+atom;
  if(100n*tot>=73n*S)throw 'failed '+i+' '+j;
  let ap=Number(tot)/Number(S);
  if(ap>max){max=ap;arg=[i,j];}checks++;
 }
 first=next;
}
return {checks,max,arg};
})());
```

```javascript
console.log((() => {
const T=1n<<48n,S=1<<20,SB=BigInt(S),B=1024n,H=16384*S,G=H/1024,NN=1n<<10n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
function srt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function l12(P,Q){
 if(P<Q||P>2n*Q)throw 'log range';let a=P-Q,c=P+Q,an=a,cn=c,s=0n;
 for(let i=0n;i<16n;i++){s+=2n*T*an/((2n*i+1n)*cn);an*=a*a;cn*=c*c;}
 if(18n*T*an>=264n*cn)throw 'log tail';
 return [s,s+17n];
}
const L2=l12(2n,1n);
function log(P,Q){let j=0n;while(P>2n*Q){Q*=2n;j++;}const [a,b]=l12(P,Q);return [a+j*L2[0],b+j*L2[1]];}
const lamb=[[1n,192n]];
for(let k=-7n;k<=1n;k++)for(let j=0n;j<16n;j++){let n=16n+j,d=16n;if(k<0n)d*=1n<<(-k);else n*=1n<<k;if(n<3n*d)lamb.push([n,d]);}
lamb.push([3n,1n]);
const aa=[];for(let k=-10;k<=-1;k++)for(let j=0;j<16;j++)aa.push((16+j)*2**(k+10));aa.push(16384);
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
for(let j=0n;j<=32n*B;j++){ft.push(Number(ce(j*e*SB,B*T)));e=ce(e*E,T);}
const peak=Number(ce(1000n*SB,2718n)),wt=[0];
for(let k=1n;k<768n;k++)wt.push(Number(srt(SB*SB*50n*NN/(314n*k*(NN-k)))+1n));
function row(pair){const [N,D]=pair,lo=[0],hi=[0];for(let k=1n;k<768n;k++){
 if(k*D<N){lo.push(0);hi.push(0);continue;}
 const [l,h]=log(k*D,N);const v=(N-k*D)*T;
 lo.push(Number(fl((k*D*l+v)*SB,D*T)));
 hi.push(Number(ce((k*D*h+v)*SB,D*T)+ce(k*k*SB,2n*(NN-k))));
 }return[lo,hi];}
let prev=row(lamb[0]),boxes=0,max=0,arg=[];
for(let j=0;j+1<lamb.length;j++){
 const [N,D]=lamb[j],k0=Number(ce(N,D)),next=row(lamb[j+1]);
 for(let i=0;i+1<aa.length;i++){let a=aa[i],b=aa[i+1];
   if(3n*BigInt(b)*D<N*16384n)continue;
   let sum=0;for(let k=k0;k<768;k++){
     let L=a*Math.max(0,next[0][k]),U=b*prev[1][k],f;
     if(L>=H)f=ft[Math.min(32768,Math.floor(L/G))];
     else if(U<=H)f=ft[Math.ceil(U/G)];
     else f=peak;
     sum+=Math.ceil(f*wt[k]/S);
   }
   const Y=BigInt(sum);
   if(4n*625n*BigInt(b)*Y*Y>=196n*16384n*SB*SB)throw 'unclosed '+j+' '+i;
   const ap=2*Math.sqrt(b/16384)*sum/S;
   if(ap>max){max=ap;arg=[j,i];}boxes++;
 }
 prev=next;
}
return {boxes,max,arg};
})());
```

This is a reduction to finitely many n and compact p,a domains. It does not certify those real boxes, and no priority or kernel-verification claim is made.
