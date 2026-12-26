"use strict";
const assert=require("node:assert/strict");
const crypto=require("node:crypto");
const fs=require("node:fs");
const rec=fs.readFileSync(process.argv[2],"utf8");
assert.equal(crypto.createHash("sha256").update(rec).digest("hex"),"a4580a978b75c7118b1d58209a12397c4effe5391797b20674b8ce52f6593087");
const oldRows=new Map(), exactR2=new Map();
for(const line of rec.split("\n")){
 const t=line.split(/\s+/), a=Number(t[1]), d=Number(t[2]), v=Number(t[3]);
 if(t[0]==="OLD"){assert(!oldRows.has(a)&&Number.isSafeInteger(v));oldRows.set(a,v);}
 if(t[0]==="R2"){assert(!exactR2.has(a*100+d)&&Number.isSafeInteger(v));exactR2.set(a*100+d,v);}
}
assert.equal(oldRows.size,9);assert.equal(exactR2.size,63);
const max=54, C=n=>n*(n-1)/2;
const bceil=n=>{let t=1,i=0;while(t<n){t*=2;i++;}return i;};
const lgs=Array.from({length:2*max+10},(_,i)=>bceil(i));
let n2=Array.from({length:max+1},(_,R)=>new Int32Array((max-R+1)**2));
let mapRows=0, fRows=0;
for(let R=1;R<=max;R++)for(let W=0;W<=max-R;W++)for(let V=0;V<=Math.min(R,W);V++){
 let n=C(R)*W;
 for(let f=1;2*f<V;f++){
  const p=W-V+2*f;
  assert(0<=p&&p<=W);
  n=Math.min(n,C(R)*p+C(Math.ceil(R/f))*(p*(W-p)+2)); fRows++;
 }
 n2[R][W*(max-R+1)+V]=n; mapRows++;
}
let rank=Array.from({length:max+1},()=>new Int32Array(max+1)),G=[];
let baseRows=0;
for(let m=1;m<=max;m++){
 const records=(BigInt(m)**BigInt(2*m+2)-1n).toString(2).length+4*m-1;
 let all=m-1;
 for(let R=1;R<=m;R++){
  let best=m-1;
  for(let W=0;W<=m-R;W++){
   const Z=m-R-W;
   const powers=Math.floor((2*m*m-R*R-W*W)/4);
   for(let V=0;V<=Math.min(R,W);V++){
    const E=n2[R][W*(max-R+1)+V]+C(R)*Z+((V+1)*W-C(V))*Z+(V+1)*Z*(Z+1)/2+powers+records;
    if(E>best)best=E; baseRows++;
   }
  }
  rank[m][R]=best+1; if(best>all)all=best;
 }
 G[m]=all+1;
}
function high(a){
 if(a>=240){
  return Math.ceil((5620*a**3+70000*a*a+320000*a+240000)/80000);
 }
 let E=-1, count=0;
 for(const k of [a,a-1])for(let r=Math.ceil(k/10);2*r<=k;r++){
  const c=k-2*r;
  for(let s=0;s<=c;s++){
   const x=c-s,cap=Math.floor(s/2);
   const j=Math.min(cap,Math.max(0,Math.floor((2*s-x)/4)));
   const z=Math.min(cap,j+1);
   const f=v=>v*(2*s-2*v-x);
   const u=Math.max(f(j),f(z));
   for(let t=1;t<=r;t++){
    const y=r-t;
    let L=x*(s*(s+1)/2+t*t)+y*(2*s*t+t*(t+1))+s*C(x)+2*(s+t)*C(y)+2*t*x*y+x*y+2;
    if(k===a-1)L+=s*x+t*(x+2*y)+s+x+t*t+6+lgs[s+1]+u;
    if(L>E)E=L; count++;
   }
  }
 }
 return E+bceil(count);
}
let bestMargin=Infinity,bad=[],witness=null,marked=0,abs=0;
for(let a=46;a<=max;a++){
 const z0=[-3,-2,-1][(a+2)%3], l=(a+2-z0)/3, kc=a+2-l;
 const clean=l*kc*(kc+1)/2-kc*kc-l*l-1, L=3;
 assert(l-kc*(kc+1)/2<=-2&&2*(a+2)-1-kc*l<=-2);
 assert(kc>=5&&kc*(kc+1)/2-(a-2-kc)>=6&&kc*kc+11*kc-9*(a-2)-23>=L);
 const oldE=oldRows.get(a);
 assert(Number.isSafeInteger(oldE));
 let midLow=-1, R=0, point=null;
 for(let r=2;10*r<a;r++){
  const b=a-2*r, ell=2*r+2, j=Math.min(b,r*(r-1));
  let low=-1, unresolved=0, dr=0;
  const clog=x=>(x-1n).toString(2).length;
  const markE=(1n+15n*(1n<<BigInt(b))+35n*(1n<<BigInt(2*b))+15n*(1n<<BigInt(3*b))+(1n<<BigInt(4*b)));
  const markC=1n+(1n<<BigInt(b))+(1n<<BigInt(2*b));
  for(let d=1;d<=b;d++){
   const e=b-d,n=d*(d+1)/2;
   let M=r*r*b+j*b+(r*(r-1)+1)*d+Math.ceil(r**3/4)+3+2*lgs[a+1];
   if(r===2){ const q=1n<<BigInt(d); M=Math.min(M,clog((1n+256n*(q-1n))*((1n+3n*q+q*q)*markE+(3n+9n*q+3n*q*q)*markC))); }
   const Y=ell*n-2*ell*e-d*d-ell*ell-3;
   if(n-e>=ell+2 && d>=4 && Y>=M+L) continue;
   const Q=r===2 && 10<=d && d<=16 ? Math.min(rank[b][d]+M,exactR2.get(a*100+d)) : rank[b][d]+M;
   assert(Number.isSafeInteger(Q));
   if(Q>low){low=Q;dr=d;}
   unresolved++;
  }
  if(unresolved)low+=bceil(unresolved);
  let mid=-1, cc=0;
  for(const k of [a,a-1])if(10*r<k){
   const c=k-2*r;
   let T=-1,nT=0;
   for(let s=0;s<=c;s++){
    const x=c-s, cap=Math.floor(s/2);
    const j=Math.min(cap,Math.max(0,Math.floor((2*s-x)/4)));
    const f=q=>q*(2*s-2*q-x);
    const q=Math.max(f(j),f(Math.min(cap,j+1)));
    for(let t=1;t<=r;t++){
     const y=r-t;
     let E=x*(2*c-x)+x*t*t+y*(2*s*t+t*(t+1))+2*(s+t)*C(y)+2*t*x*y+x*y+2;
     if(k===a-1) E+=s*x+t*(x+2*y)+s+x+t*t+6+lgs[s+1]+q;
     T=Math.max(T,E);nT++;
    }
   }
   mid=Math.max(mid,G[c]+T+bceil(nT)); cc++;
  }
  mid+=bceil(cc);
  if(low<=mid)marked++; else abs++;
  const E=Math.min(low,mid);
  if(E>midLow){midLow=E;point=[r,low,mid,dr];}
  R++;
 }
 midLow+=bceil(R);
 const highE=high(a);
 const margin=clean-Math.max(midLow,highE,oldE)-2-L;
 if(margin<bestMargin){bestMargin=margin;witness=[a,clean,oldE,highE,midLow,point];}
 console.log('ROW',a,clean,oldE,highE,midLow,margin);
 if(margin<=0)bad.push(a);
}
console.log("finite BNV rows",mapRows,fRows,baseRows);
console.log("marked/absolute choices",marked,abs);
console.log("minimum exact margin",bestMargin,JSON.stringify(witness),"failed",JSON.stringify(bad));

assert.equal(bad.length,0);
console.log("whole finite bridge 46..54 PASS");