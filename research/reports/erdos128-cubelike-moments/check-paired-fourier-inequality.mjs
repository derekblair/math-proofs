import assert from "node:assert/strict";
const mod=(a,b)=>(a%b+b)%b;
function par(x){let z=0;while(x){x&=x-1;z^=1;}return z;}
let pairs=0,caps=0;
for(let M=0;M<=60;M++)for(let x=-M;x<=70;x++)for(let y=-M;y<=70;y++){
 assert(x*y*(x+y+M)<=x*x*(x+M)+y*y*(y+M));
 pairs++;
}
function audit(S,r){
 const N=1<<r, m=S.length;
 if(!m)return;
 const set=new Set(S);
 if(S.some(x=>S.some(y=>set.has(x^y))))return;
 const F=Array.from({length:N},(_,u)=>S.reduce((s,x)=>s+1-2*par(x&u),0));
 let h=1;for(let i=2;i<N;i++)if(F[i]<F[h])h=i;
 const M=-F[h];
 let y1=0,y2=0,c2=0,c3=0,cost=0,pair=0;
 for(let u=1;u<N;u++){
  const x=F[u];c2+=x*x;c3+=x**3;cost+=x*x*(x+M);
  if(u!==h){y1+=x*F[u^h];y2+=x*F[u^h]**2;}
  if(u!==h&&u<(u^h)){const z=F[u^h];pair+=x*z*(x+z+M);}
 }
 assert.equal(y1,-M*(N-2*m));assert.equal(y2,m*M*(m-M));
 assert.equal(c2,N*m-m*m);assert.equal(c3,-(m**3));
 assert.equal(2*pair,2*M*m*m-N*M*M);assert(pair<=cost);
 assert(2*M*(N*m-2*m*m)-2*m**3+N*M*M>=0);
 caps++;
}
for(let mask=1;mask<1<<15;mask++){const S=[];for(let i=1;i<16;i++)if((mask>>(i-1))&1)S.push(i);audit(S,4);}
let state=41391;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>8)%n;};
for(let r=5;r<=8;r++)for(let t=0;t<200;t++){
 const N=1<<r,S=[],allowed=Array(N).fill(true);allowed[0]=false;
 const a=Array.from({length:N-1},(_,j)=>j+1);
 for(let j=a.length-1;j>0;j--){const z=rnd(j+1);[a[z],a[j]]=[a[j],a[z]];}
 for(const x of a)if(allowed[x]){for(const y of S)allowed[x^y]=false;S.push(x);}
 audit(S,r);
}
assert(43n**2n<3n*25n**2n);
console.log({pairs,caps});
