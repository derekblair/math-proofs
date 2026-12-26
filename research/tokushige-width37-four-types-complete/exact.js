"use strict";
const assert=require("node:assert/strict"),n=37,K=38,k=12;
const C=Array.from({length:K},(_,i)=>Array(i+1).fill(1n));for(let i=2;i<K;i++)for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
const M=(n,a,b)=>C[n][a]*C[n-a][b];
const laws=new Map();
function pool(s,p){return Array.from({length:3},(_,i)=>Math.floor(s/3)+ +((i-p+3)%3<s%3));}
function bank(s){
 if(laws.has(s))return laws.get(s);
 const p=pool(s,0),total=M(s,p[0],p[1]),seen=new Map();
 for(let a=0;a<=s;a++)for(let b=0;b<=s-a;b++){
  const c=s-a-b,W=Array(K*K).fill(0n);
  for(let i=0;i<=Math.min(a,p[0]);i++)for(let j=0;j<=Math.min(a-i,p[1]);j++){
   const l=a-i-j;if(l>p[2])continue;
   for(let x=0;x<=Math.min(b,p[0]-i);x++)for(let y=0;y<=Math.min(b-x,p[1]-j);y++){
    const z=b-x-y;if(z>p[2]-l)continue;
    W[(i+y+p[2]-l-z)*K+j+z+p[0]-i-x]+=M(a,i,j)*M(b,x,y)*M(c,p[0]-i-x,p[1]-j-y);
   }
  }
  assert.equal(W.reduce((a,b)=>a+b,0n),total);
  seen.set(W.join(","),W.map((v,i)=>[Math.floor(i/K),i%K,v]).filter(([, ,v])=>v));
 }
 const x=[total,[...seen.values()]];laws.set(s,x);return x;
}
function bad(i,j,r){const t=n-i-j;return +(Math.min(i,j,t)<k+1-r||Math.max(i,j,t)>k+r);}

const targets=["1+10+10+16","1+10+13+13","1+11+11+14","2+7+14+14","2+8+13+14","2+10+11+14","2+11+11+13","3+8+13+13","3+10+11+13","4+5+14+14","4+7+7+19","4+7+10+16","4+7+13+13","4+8+8+17","4+8+11+14","4+10+10+13","4+11+11+11","5+5+11+16","5+5+13+14","5+7+8+17","5+7+11+14","5+8+8+16","5+8+10+14","5+8+11+13","5+10+11+11","6+10+10+11","7+7+7+16","7+7+10+13","7+8+8+14","7+8+11+11","7+10+10+10","8+8+8+13","8+8+10+11"];
function lawNum(s){return bank(s)[1].map(l=>l.map(([x,y,w])=>[x*K+y,Number(w)]));}
const sym=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function convolve(A,B){
 const out=new Float64Array(K*K);
 for(const [i,u] of A)for(const [j,v] of B)out[i+j]+=u*v;
 return out;
}
function code(F,t,p){
 let c="";
 for(let x=0;x<=t;x++)for(let y=0;y<=t-x;y++){
   const z=[x,y,t-x-y];c+=F[z[p[0]]*K+z[p[1]]]+",";
 }
 return c;
}
function firstPair(a,b){
 const t=a+b,X=new Map();
 for(const A of lawNum(a))for(const B of lawNum(b)){
  const F=convolve(A,B);
  let sig=null;
  for(const p of sym){const z=code(F,t,p);if(sig===null||z<sig)sig=z;}
  if(!X.has(sig)){
    const S=[];for(let i=0;i<K*K;i++)if(F[i])S.push([i,F[i]]);
    S.sort((a,b)=>b[1]-a[1]);
    X.set(sig,[Uint16Array.from(S,z=>z[0]),Float64Array.from(S,z=>z[1])]);
  }
 }
 return [...X.values()];
}
// Check exact closure of every local law bank under global hue permutations.
for(const m of [...new Set(targets.flatMap(S=>S.split("+").map(Number)))]){
 const dense=lawNum(m).map(L=>{const f=new Float64Array(K*K);for(const [i,x] of L)f[i]=x;return f;});
 const has=new Set(dense.map(L=>code(L,m,sym[0])));
 for(const L of dense)for(const p of sym)assert(has.has(code(L,m,p)));
}
for(const id of targets){
 const S=id.split("+").map(Number),cap=S.reduce((x,i)=>x*bank(i)[0],1n);
 assert(cap<2n**53n);let Min=[Number(cap),Number(cap),Number(cap)],Bcount=0;
 const [a,b,c,d]=S, nA=a+b,nB=c+d, AA=firstPair(a,b), CC=lawNum(c),DD=lawNum(d);
 assert.equal(nA+nB,n);
 const cont=new Float64Array(K*K),pref=new Float64Array(K*K);
 for(const C of CC)for(const D of DD){
  const F=convolve(C,D);Bcount++;
  for(let x=0;x<=nB;x++){
   let z=0;for(let y=0;y<=nB-x;y++){z+=F[x*K+y];pref[x*K+y]=z;}
  }
  for(let rank=4;rank<=6;rank++){
    const l=k+1-rank,u=k+rank;
    for(let a=0;a<=nA;a++)for(let b=0;b<=nA-a;b++){
     let w=0;
     for(let x=Math.max(0,l-a);x<=Math.min(nB,u-a);x++){
      const lo=Math.max(0,l-b,n-u-a-b-x),hi=Math.min(nB-x,u-b,n-l-a-b-x);
      if(lo<=hi)w+=pref[x*K+hi]-(lo?pref[x*K+lo-1]:0);
     }
     if(Bcount<4 && (a+b)%3===0){
       let ww=0;
       for(let x=0;x<=nB;x++)for(let y=0;y<=nB-x;y++)if(!bad(a+x,b+y,rank))ww+=F[x*K+y];
       assert.equal(w,ww);
     }
     cont[a*K+b]=w;
    }
    let best=Min[rank-4];
    for(const [ix,ww] of AA){
      let w=0,j=0;
      while(j<ix.length&&w<best){w+=ww[j]*cont[ix[j]];j++;}
      if(j===ix.length&&w<best)best=w;
    }
    assert(Number.isSafeInteger(best));Min[rank-4]=best;
  }
 }
 const failMass=Min.map(x=>cap-BigInt(x)),mass=failMass.reduce((a,b)=>a+b,0n);
 console.log(JSON.stringify({id,first:AA.length,second:Bcount,bad:failMass.map(String),mass:String(mass),cap:String(cap),pass:mass<cap}));
}
