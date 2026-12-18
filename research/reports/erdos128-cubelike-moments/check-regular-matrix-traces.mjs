import assert from "node:assert/strict";
const sum=v=>v.reduce((s,t)=>s+t,0n);
const abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y];}return x;}
const frac=(a,b=1n)=>{if(!b)throw Error("bad denominator");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>frac(a*d+c*b,b*d);
const mul=([a,b],[c,d])=>frac(a*c,b*d);
const eq=(a,b)=>assert.deepEqual(a,b);
const FS=xs=>xs.reduce(add,[0n,1n]);
const M=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(f(i,j))));
const mulM=(A,B)=>M(A.length,(i,j)=>sum(A[i].map((x,k)=>x*B[k][j])));
const tr=A=>sum(A.map((r,i)=>r[i]));
let cases=0,blocks=0,nonBoolean=0;
function audit(A,w,evals){
    const n=A.length,N=BigInt(n),d=sum(A[0]),norm=sum(w.map(x=>x*x));
    const mu=-evals.at(-1);
    for(let i=0;i<n;i++){
      assert.equal(sum(A[i]),d);
      assert.equal(sum(A[i].map((x,j)=>x*w[j])),-mu*w[i]);
    }
    assert.equal(sum(w),0n);
    const AA=mulM(A,A),AAA=mulM(AA,A);
    assert.equal(tr(AAA),0n);
    assert.equal(sum(A.flatMap((r,i)=>r.map((x,j)=>x*x*w[i]*w[j]))),-mu*norm);
    assert.equal(sum(A.flatMap((r,i)=>r.map((x,j)=>x*AA[i][j]*w[i]*w[j]))),0n);
    const P=evals.map(l=>{
      let X=M(n,(i,j)=>+(i===j)),den=1n;
      for(const r of evals)if(r!==l){
        X=mulM(X,M(n,(i,j)=>A[i][j]-(i===j?r:0n)));
        den*=l-r;
      }
      return [X,den];
    });
    const Q=(i,j)=>frac(sum(P[i][0].flatMap((r,a)=>r.map((x,b)=>x*P[j][0][b][a]*w[a]*w[b]))),P[i][1]*P[j][1]);
    const ch=x=>x*x*(x+mu);
    let first=[],second=[],merged=[],charge=[];
    for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++){
       const q=Q(i,j),x=evals[i],y=evals[j];assert(q[0]>=0n);
       if(!i||!j){eq(q,(!i&&j===P.length-1)||(!j&&i===P.length-1)?frac(norm,N):frac(0n));}
       else{
          first.push(mul(q,frac(x*y)));
          second.push(mul(q,frac(x*x*y)));
          merged.push(mul(q,frac(x*y*(x+y+mu),2n)));
          charge.push(mul(q,frac(ch(x)+ch(y),2n)));
       }
       blocks++;
    }
    eq(FS(first),frac(-mu*norm*(N-2n*d),N));
    eq(FS(second),frac(mu*d*(d-mu)*norm,N));
    eq(FS(merged),frac(mu*(2n*d*d-N*mu)*norm,2n*N));
    eq(FS(charge),frac(norm*(N*mu*d-d*d*(d+mu)),N));
    if(new Set(w.map(abs)).size>1)nonBoolean++;
    cases++;
}
const P=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)P.push([i,j]);
const A=M(10,(i,j)=>+P[i].every(x=>!P[j].includes(x)));
for(let r=0;r<5;r++)for(let s=-3;s<=3;s++)audit(A,P.map(v=>(v.includes(r)?3n:-2n)+BigInt(s)*(v.includes((r+1)%5)?3n:-2n)),[3n,1n,-2n]);
for(let r=2;r<=15;r++)audit(M(2*r,(i,j)=>+((i<r)!==(j<r))),Array.from({length:2*r},(_,i)=>i<r?1n:-1n),[BigInt(r),0n,-BigInt(r)]);
audit(M(6,(i,j)=>+([1,5].includes((j+6-i)%6))),[1n,-1n,1n,-1n,1n,-1n],[2n,1n,-1n,-2n]);
console.log({cases,blocks,nonBoolean});
