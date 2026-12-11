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

const targets=["2+2+2+5+26","2+2+2+8+23","2+2+2+11+20","2+2+2+14+17","2+2+3+13+17","2+2+3+14+16","2+2+4+4+25","2+2+4+7+22","2+2+4+10+19","2+2+4+13+16","2+2+5+5+23","2+2+5+8+20","2+2+5+11+17","2+2+5+14+14","2+2+6+10+17","2+2+6+11+16","2+2+6+13+14","2+2+7+7+19","2+2+7+10+16","2+2+7+13+13","2+2+8+8+17","2+2+8+9+16","2+2+8+11+14","2+2+9+10+14","2+2+9+11+13","2+2+10+10+13","2+2+10+11+12","2+2+11+11+11","2+3+3+13+16","2+3+4+11+17","2+3+4+14+14","2+3+5+8+19","2+3+5+10+17","2+3+5+11+16","2+3+5+13+14","2+3+6+13+13","2+3+7+8+17","2+3+7+11+14","2+3+8+8+16","2+3+8+10+14","2+3+8+11+13","2+3+10+11+11","2+4+4+4+23","2+4+4+5+22","2+4+4+7+20","2+4+4+8+19","2+4+4+10+17","2+4+4+11+16","2+4+4+13+14","2+4+5+7+19","2+4+5+9+17","2+4+5+10+16","2+4+5+13+13","2+4+6+8+17","2+4+6+11+14","2+4+7+7+17","2+4+7+8+16","2+4+7+10+14","2+4+7+11+13","2+4+8+8+15","2+4+8+9+14","2+4+8+10+13","2+4+8+11+12","2+4+9+11+11","2+4+10+10+11","2+5+5+5+20","2+5+5+6+19","2+5+5+8+17","2+5+5+9+16","2+5+5+10+15","2+5+5+11+14","2+5+5+12+13","2+5+6+7+17","2+5+6+8+16","2+5+6+10+14","2+5+6+11+13","2+5+7+7+16","2+5+7+8+15","2+5+7+9+14","2+5+7+10+13","2+5+7+11+12","2+5+8+8+14","2+5+8+9+13","2+5+8+10+12","2+5+8+11+11","2+5+9+10+11","2+5+10+10+10","2+6+6+10+13","2+6+7+8+14","2+6+7+11+11","2+6+8+8+13","2+6+8+10+11","2+6+9+10+10","2+7+7+7+14","2+7+7+8+13","2+7+7+10+11","2+7+8+8+12","2+7+8+9+11","2+7+8+10+10","2+8+8+8+11","2+8+8+9+10","3+3+3+11+17","3+3+3+14+14","3+3+4+8+19","3+3+4+10+17","3+3+4+11+16","3+3+4+13+14","3+3+5+7+19","3+3+5+10+16","3+3+5+13+13","3+3+6+11+14","3+3+7+7+17","3+3+7+8+16","3+3+7+10+14","3+3+7+11+13","3+3+8+10+13","3+3+9+11+11","3+3+10+10+11","3+4+4+4+22","3+4+4+7+19","3+4+4+10+16","3+4+4+13+13","3+4+5+5+20","3+4+5+8+17","3+4+5+11+14","3+4+6+8+16","3+4+6+10+14","3+4+6+11+13","3+4+7+7+16","3+4+7+9+14","3+4+7+10+13","3+4+8+8+14","3+4+8+9+13","3+4+8+10+12","3+4+8+11+11","3+4+9+10+11","3+4+10+10+10","3+5+5+5+19","3+5+5+7+17","3+5+5+8+16","3+5+5+10+14","3+5+5+11+13","3+5+6+7+16","3+5+6+10+13","3+5+7+7+15","3+5+7+8+14","3+5+7+9+13","3+5+7+10+12","3+5+7+11+11","3+5+8+8+13","3+5+8+10+11","3+5+9+10+10","3+6+6+6+16","3+6+6+8+14","3+6+6+11+11","3+6+7+7+14","3+6+7+8+13","3+6+7+10+11","3+6+8+10+10","3+7+7+7+13","3+7+7+8+12","3+7+7+9+11","3+7+7+10+10","3+7+8+8+11","3+7+8+9+10","3+8+8+8+10","4+4+4+4+21","4+4+4+5+20","4+4+4+6+19","4+4+4+7+18","4+4+4+8+17","4+4+4+9+16","4+4+4+10+15","4+4+4+11+14","4+4+4+12+13","4+4+5+5+19","4+4+5+7+17","4+4+5+8+16","4+4+5+10+14","4+4+5+11+13","4+4+6+7+16","4+4+6+10+13","4+4+7+7+15","4+4+7+8+14","4+4+7+9+13","4+4+7+10+12","4+4+7+11+11","4+4+8+8+13","4+4+8+10+11","4+4+9+9+11","4+4+9+10+10","4+5+5+5+18","4+5+5+6+17","4+5+5+7+16","4+5+5+8+15","4+5+5+9+14","4+5+5+10+13","4+5+5+11+12","4+5+6+6+16","4+5+6+8+14","4+5+6+9+13","4+5+6+11+11","4+5+7+7+14","4+5+7+8+13","4+5+7+10+11","4+5+8+8+12","4+5+8+9+11","4+5+8+10+10","4+5+9+9+10","4+6+6+7+14","4+6+6+8+13","4+6+6+10+11","4+6+7+7+13","4+6+7+8+12","4+6+7+9+11","4+6+7+10+10","4+6+8+8+11","4+6+8+9+10","4+7+7+7+12","4+7+7+8+11","4+7+7+9+10","4+7+8+8+10","4+7+8+9+9","4+8+8+8+9","5+5+5+5+17","5+5+5+6+16","5+5+5+7+15","5+5+5+8+14","5+5+5+9+13","5+5+5+10+12","5+5+5+11+11","5+5+6+7+14","5+5+6+8+13","5+5+6+10+11","5+5+7+7+13","5+5+7+8+12","5+5+7+9+11","5+5+7+10+10","5+5+8+8+11","5+5+8+9+10","5+6+6+7+13","5+6+6+10+10","5+6+7+7+12","5+6+7+8+11","5+6+7+9+10","5+6+8+8+10","5+7+7+7+11","5+7+7+8+10","5+7+7+9+9","5+7+8+8+9","5+8+8+8+8","6+6+6+6+13","6+6+6+8+11","6+6+7+7+11","6+6+7+8+10","6+7+7+7+10","6+7+7+8+9","6+7+8+8+8","7+7+7+7+9","7+7+7+8+8"];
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

function bestDot(AA,cont,best){
 for(const [ix,ww] of AA){
  let w=0,j=0;while(j<ix.length&&w<best){w+=ww[j]*cont[ix[j]];j++;}
  if(j===ix.length&&w<best)best=w;
 }
 return best;
}
for(const id of targets){
 const S=id.split("+").map(Number),cap=S.reduce((x,i)=>x*bank(i)[0],1n);assert(cap<2n**53n);
 const [z,a,b,c,d]=S,nA=a+b,nB=c+d,nAZ=z+nA;
 const AA=firstPair(a,b), CC=lawNum(c),DD=lawNum(d),ZZ=lawNum(z);
 const pref=new Float64Array(K*K),Q=new Float64Array(K*K),V=new Float64Array(K*K),L=new Float64Array(K*K);
 let minGood=[Number(cap),Number(cap),Number(cap)],lowGood=[Number(cap),Number(cap),Number(cap)], Bcount=0;
 for(let i=0;i<CC.length;i++)for(let j=c===d?i:0;j<DD.length;j++){
  const F=convolve(CC[i],DD[j]);Bcount++;
  for(let x=0;x<=nB;x++){let z=0;for(let y=0;y<=nB-x;y++){z+=F[x*K+y];pref[x*K+y]=z;}}
  for(let r=4;r<=6;r++){
   const lo=k+1-r,hi=k+r;
   for(let a=0;a<=nAZ;a++)for(let b=0;b<=nAZ-a;b++){
    let w=0;
    for(let x=Math.max(0,lo-a);x<=Math.min(nB,hi-a);x++){
     const l=Math.max(0,lo-b,n-hi-a-b-x),h=Math.min(nB-x,hi-b,n-lo-a-b-x);
     if(l<=h)w+=pref[x*K+h]-(l?pref[x*K+l-1]:0);
    }
    if(Bcount<=3 && (a+b)%3===0){
     let ww=0;for(let x=0;x<=nB;x++)for(let y=0;y<=nB-x;y++)if(!bad(a+x,b+y,r))ww+=F[x*K+y];
     assert.equal(w,ww);
    }
    Q[a*K+b]=w;
   }
   L.fill(Infinity);
   for(const Z of ZZ){
    for(let a=0;a<=nA;a++)for(let b=0;b<=nA-a;b++){
     const i=a*K+b;
     let g=0;for(const [j,w] of Z)g+=w*Q[i+j];
     V[i]=g;if(g<L[i])L[i]=g;
    }

   }
   lowGood[r-4]=bestDot(AA,L,lowGood[r-4]);
  }
 }
 assert(lowGood.every(Number.isSafeInteger));
 const badExact=lowGood.map(x=>cap-BigInt(x)), mass=badExact.reduce((a,b)=>a+b,0n);
 const adapt=lowGood.map(x=>cap-BigInt(x)).reduce((a,b)=>a+b,0n);
 console.log(JSON.stringify({id,first:AA.length,second:Bcount,folded:ZZ.length,bad:badExact.map(String),mass:String(mass),cap:String(cap),pass:mass<cap,adaptive:String(adapt)}));
}
