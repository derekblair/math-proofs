# Both signed derivative bounds for every tilt at intensity at least 512

**Status:** written analytic proof with exact external interval certificates, not Lean-verified. Let X~Bin(n,p), 0<p<1, q=n min(p,1−p), and write M for either signed KL moment. Then for q≥512 and every 0<a≤1,

    2 a^(3/2) M'(1−a) ≤ 2/e.

Integrating gives M(s)−M(0) ≤ (2/e)((1−s)^(-1/2)−1) for 0≤s<1 in this intensity range. This is a stronger sufficient bound for Agrawal IV.2, not an unrestricted proof of the derivative conjecture.

By reflection assume p≥1/2 for the outward sign. The [inward local-mesh proof](DERIVATIVE-INWARD-LOCAL-MESH.md) already handles the other sign at this same threshold. For the outward sign, [the tilt extremes](DERIVATIVE-OUTWARD-TILT.md) cover τ=aq≤1/2 and τ≥60. Below is the proof in between.

Use the [outward compact notation](DERIVATIVE-OUTWARD-COMPACT.md): ρ=q/n, y=k/q, dρ(y)=D(k)/q, g(y)=F(τdρ(y)), F(z)=z exp(−z), and h(y)=(1−ρy)^(-1/2). The normalized interior lattice sum is bounded by sqrt(2τ/π) times the right sum of y^(-1/2)g(y)h(y) on [0,1] with spacing δ=1/q. Use the [weighted right-rule inequality](DERIVATIVE-INWARD-LOCAL-MESH.md): at positive variation point t the local weight is at most min(2sqrt(δ),2δ/sqrt(t)). Here the total positive variation of gh is at most V=(2h(1)−1)/e. The partial last cell may be omitted from the sum and included in the integral.

For a chosen Y∈(0,1), put C(z)=1/e for z≤1 and C(z)=F(z) otherwise. On y≤Y, dρ(y)≥dρ(Y), so g≤C(τdρ(Y)). The positive variation of gh in this range is at most (2h(Y)−1)C(τdρ(Y)), because g is unimodal and h increases from 1. On y≥Y, use V and the smaller weight. Before multiplying by sqrt(2τ/π), this bounds the mesh error by the lesser of 2sqrt(δ)V and

    2sqrt(δ)(2h(Y)−1)C(τdρ(Y)) + 2δV/sqrt(Y).

The excluded k=0 atom contributes at most 2sqrt(τ/q)C(τ dρ(0)), not the global 1/e substitute. The cut can lie inside a mesh cell because the bound acts on the variation measure, not whole cells.

The accompanying exact replay takes q≥512 in the monotone mesh factors. For each box, C uses the lower τ and lower ρ, h the upper ρ, and the outside factors the upper τ. The same monotonicity and fixed-point enclosures as the [outward continuum proof](DERIVATIVE-OUTWARD-COMPACT.md) are used; the applied bounds now include the finite-n mesh and endpoint error per box. There are 32 ρ blocks of width 1/64 and 476 τ blocks of width 1/8, covering the full compact window. Each uses 512 u subdivisions after y=u². Try nine positive cutoffs Y=(m/512)² alongside the global variation bound. Then every box is strictly below 0.72, which is less than 2/e since e<2.72. The reported floating-point maximum is diagnostic only.

```javascript
console.log((() => {
const S=1n<<40n,N=512n,N2=N*N,B=1024n;
function fl(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function ce(a,b){return -fl(-a,b)}
function logI(P,Q){if(P<Q||P>2n*Q)throw 'range';
 let A=P-Q,C=P+Q,an=A,cn=C,t=0n;
 for(let j=0n;j<16n;j++){t+=2n*S*an/((2n*j+1n)*cn);an*=A*A;cn*=C*C;}
 if(18n*S*an>=264n*cn)throw 'remainder';
 return [t,t+17n];
}
function sqrt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
const l2=logI(2n,1n),d=[],h=[];
for(let j=0n;j<=32n;j++){let dr=[],hr=[];for(let k=0n;k<=N;k++){
  let A=k*k,p0=0n,p1=0n;
  if(k){let v=k,s=0n;while(v<N){v*=2n;s++;}
    let [l,u]=logI(v,N);
    p0=fl(2n*A*(l-s*l2[1]),N2); p1=ce(2n*A*(u-s*l2[0]),N2);}
  if(j===0n){p0+=S*(N2-A)/N2;p1+=S*(N2-A)/N2;}
  else{let P=64n*N2-j*A,Q=(64n-j)*N2;let [l,u]=logI(P,Q);p0+=fl(P*l,j*N2);p1+=ce(P*u,j*N2);}
  dr.push([p0<0n?0n:p0,p1]);const P=64n*N2;hr.push(sqrt((S*S*P)/(P-j*A))+1n);
}d.push(dr);h.push(hr);}
const eS=ce(S*(2n*B*B-2n*B+1n),2n*B*B),F=[];let m=S;
for(let i=0n;i<=100000n;i++){F.push(ce(i*m,B));m=ce(m*eS,S);}
const peak=ce(1000n*S,2718n);
const Q=512n,cut=[32n,48n,64n,96n,128n,192n,256n,320n,384n];
function su(a,b){return sqrt(S*S*a/b)+1n}
function mul(a,b){return ce(a*b,S)}
function cap(v){return v>=S?F[Number(fl(v*B,S))]:peak}
const M=2n*su(1n,Q);
let max=0, arg=null,checks=0;
for(let j=0;j<32;j++)for(let l=4n;l<480n;l++){
 let sum=0n;
 for(let k=0;k<Number(N);k++){let a=fl(l*d[j][k+1][0],8n),b=ce((l+1n)*d[j+1][k][1],8n);
   let f=a>=S?F[Number(fl(a*B,S))]:b<=S?F[Number(ce(b*B,S))]:peak;
   if(f===undefined)throw 'table range';
   sum+=ce(f*h[j+1][k+1],S);
 }
 const root=su(25n*(l+1n),314n),v=mul(2n*h[j+1][Number(N)]-S,peak);
 let mesh=mul(M,v);
 for(const m of cut){
   const i=Number(m);
   const first=mul(M,mul(2n*h[j+1][i]-S,cap(fl(l*d[j][i][0],8n))));
   const rest=mul(ce(2n*S*N,Q*m),v);
   if(first+rest<mesh)mesh=first+rest;
 }
 const atom=mul(2n*su(l+1n,8n*Q),cap(fl(l*d[j][0][0],8n)));
 const total=ce(2n*root*sum,N*S)+mul(root,mesh)+atom;
 if(100n*total>=72n*S)throw 'failed '+j+' '+l;
 const approx=Number(total)/Number(S);
 if(approx>max){max=approx;arg=[j,Number(l)];}
 checks++;
}
return {checks,max,arg};
})());
```
