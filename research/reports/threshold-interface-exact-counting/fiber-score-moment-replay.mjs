import assert from 'node:assert/strict';
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){if(d<0n){n=-n;d=-d;}assert(d);const g=gcd(n,d);return [n/g,d/g];}
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d), neg=([a,b])=>[-a,b];
const sub=(x,y)=>add(x,neg(y)), mul=([a,b],[c,d])=>Q(a*c,b*d), div=([a,b],[c,d])=>Q(a*d,b*c);
const rz=a=>a[0]===0n;
const sg=([a])=>a<0n?-1:a>0n?1:0;

function nonsingularSolve(A,b){
 const n=A.length,U=A.map((row,i)=>[...row,b[i]].map(x=>Q(x)));
 for(let j=0;j<n;j++){
   let p=U.findIndex((row,i)=>i>=j&&!rz(row[j]));if(p<0)return null;
   [U[j],U[p]]=[U[p],U[j]];
   const v=U[j][j];for(let k=j;k<=n;k++)U[j][k]=div(U[j][k],v);
   for(let i=0;i<n;i++)if(i!==j){const w=U[i][j];if(!rz(w))for(let k=j;k<=n;k++)U[i][k]=sub(U[i][k],mul(w,U[j][k]));}
 }
 return U.map(row=>row[n]);
}
function trim(p){while(p.length&&rz(p.at(-1)))p.pop();return p;}
function rem(a,b){a=[...a];while(a.length>=b.length){const d=a.length-b.length,c=div(a.at(-1),b.at(-1));
 for(let i=0;i<b.length;i++)a[i+d]=sub(a[i+d],mul(c,b[i]));trim(a);}return a;}
function roots(p,cap){
 const chain=[p,p.slice(1).map((a,i)=>mul(a,Q(BigInt(i+1))))];
 while(chain.at(-1).length>1){const r=rem(chain.at(-2),chain.at(-1)).map(neg);assert(r.length);chain.push(r);}
 function variation(t){
   const x=Q(t,2n), ss=chain.map(f=>sg(f.reduceRight((v,c)=>add(mul(v,x),c),Q(0n)))).filter(x=>x);
   return ss.slice(1).filter((x,i)=>x!==ss[i]).length;
 }
 const out=[];
 function split(a,b,va,vb){
   if(va===vb)return;
   if(a===b){assert.equal(va-vb,1);out.push(a);return;}
   const m=a+(b-a)/2n,vm=variation(2n*m+1n);
   split(a,m,va,vm);split(m+1n,b,vm,vb);
 }
 split(-cap,cap,variation(-2n*cap-1n),variation(2n*cap+1n));assert.equal(out.length,p.length-1);
 return out;
}
function reconstruct(M,s,cap){
 let r=0;
 for(let t=1;t<=s+1;t++){
    const A=Array.from({length:t},(_,i)=>Array.from({length:t},(_,j)=>M[i+j]));
    if(!nonsingularSolve(A,Array(t).fill(0n)))break;
    r=t;
 }
 if(r>s)return null;
 assert(r>0);
 const A=Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>M[i+j]));
 const c=nonsingularSolve(A,M.slice(r,2*r).map(x=>-x));assert(c);
 const rt=roots(c.concat([Q(1n)]),cap);
 const v=nonsingularSolve(Array.from({length:r},(_,i)=>rt.map(x=>x**BigInt(i))),M.slice(0,r));
 return new Map(rt.map((x,i)=>{assert.equal(v[i][1],1n);assert(v[i][0]>0n);return [x,v[i][0]];}));
}
function dom(points,queries,d){
 const out=Array(queries.length).fill(0n);
 function rec(a,b,j){
    if(a.length===0||b.length===0)return;
    if(j===d){for(const v of b)out[v]+=BigInt(a.length);return;}
    const v=a.map(i=>[points[i][j],0,i]).concat(b.map(i=>[queries[i][j],1,i]));
    v.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:a[1]-b[1]||a[2]-b[2]);
    const mid=v.length>>1,A=[],B=[],C=[],D=[];
    for(let k=0;k<v.length;k++){const [,kind,id]=v[k];(k<mid?(kind?B:A):(kind?D:C)).push(id);}
    rec(A,B,j);rec(C,D,j);rec(A,D,j+1);
 }
 rec(points.map((_,i)=>i),queries.map((_,i)=>i),0);
 return out;
}
function schedules(n){return Array.from({length:1<<n},(_,i)=>i);}
function dot(w,mask){return w.reduce((s,x,j)=>s+(mask>>j&1?x:0n),0n);}
const Mtest={subsets:0,fibers:0,good:0,bad:0,moments:0,tieCuts:0};
function evaluate(g,k,l,s,thr){
 const X=schedules(k),Y=schedules(l),t=2*s;
 const PX=X.map(x=>g.map(z=>-dot(z.a,x)));
 const QY=Y.map(y=>g.map(z=>dot(z.b,y)-z.t));
 const score=(x,y)=>g.reduce((v,z,i)=>v+(PX[x][i]<=QY[y][i]?z.w:0n),0n);
 const cap=g.reduce((v,z)=>v+abs(z.w),0n);
 const bin=Array.from({length:t+1},(_,i)=>Array.from({length:i+1},(_,j)=>i===0||j===0||j===i?1n:0n));
 for(let i=2;i<=t;i++)for(let j=1;j<i;j++)bin[i][j]=bin[i-1][j-1]+bin[i-1][j];
 const histM=Y.map(()=>Array(t+1).fill(0n));
 function expand(I,co,begin){
    const a=PX.map(p=>I.map(i=>p[i])),b=QY.map(p=>I.map(i=>p[i]));
    const cnt=dom(a,b,I.length);Mtest.subsets++;
    for(let y=0;y<Y.length;y++){
      const raw=a.filter(z=>z.every((v,j)=>v<=b[y][j])).length;
      assert.equal(cnt[y],BigInt(raw));
      for(let d=0;d<=t;d++)histM[y][d]+=co[d]*cnt[y];
    }
    if(I.length>=t)return;
    for(let j=begin;j<g.length;j++){
      const nex=co.map((_,d)=>co.slice(0,d).reduce((a,b,l)=>a+b*g[j].w**BigInt(d-l)*bin[d][l],0n));
      expand([...I,j],nex,j+1);
    }
 }
 expand([],Array.from({length:t+1},(_,i)=>i===0?1n:0n),0);
 for(const y of Y){
    const truth=new Map();
    for(const x of X){const z=score(x,y);truth.set(z,1n+(truth.get(z)??0n));}
    for(let j=0;j<=t;j++){assert.equal(histM[y][j],[...truth].reduce((v,[z,h])=>v+h*z**BigInt(j),0n));Mtest.moments++;}
    const u=reconstruct(histM[y],s,cap);Mtest.fibers++;
    if(truth.size>s){assert.equal(u,null);Mtest.bad++;}
    else{assert(u);assert.equal(u.size,truth.size);for(const [z,h] of truth){assert.equal(u.get(z),h);if(z===thr)Mtest.tieCuts++;}Mtest.good++;}
    const accepted=(u??truth).entries();assert.equal([...accepted].reduce((v,[z,h])=>v+(z>=thr?h:0n),0n),BigInt(X.filter(x=>score(x,y)>=thr).length));
 }
}
let st=1009;function rnd(m){st=(Math.imul(1664525,st)+1013904223)>>>0;return st%m;}
const rand=(n)=>BigInt(rnd(2*n+1)-n);
for(let f=0;f<30;f++){
 const k=3+f%2,l=3,g=Array.from({length:3+f%5},(_,j)=>({
  a:Array.from({length:k},()=>rand(5)),b:Array.from({length:l},()=>rand(5)),t:rand(12),
  w:(f%3===0?1n<<BigInt(15*j):1n)*(j%2===0?1n:-1n)*BigInt(1+rnd(7))}));
 evaluate(g,k,l,1+f%5,0n);
}
// Many globally different weights, but only one relevant bottom gate per key.
const k=4,l=3, g=schedules(l).map(key=>({
 a:Array(k).fill(1n),b:Array.from({length:l},(_,i)=>key>>i&1?5n:-5n),
 t:0n, // patched below to the gate's key-specific threshold 
 w:(1n<<BigInt(14*key))*(key%2?1n:-1n)}));
g.forEach((z,i)=>{z.t=5n*BigInt(i.toString(2).replace(/0/g,"").length)+BigInt(i%k+1);});
evaluate(g,k,l,2,0n);

let ombChecks=0, subcubes=0;
for(let n=1;n<=8;n++)for(let trial=0;trial<15;trial++){
 const w=[], sums=[0n,0n], theta=BigInt(1+rnd(17));
 for(let i=0;i<n;i++){
   const q=i%2===0?theta+sums[1]+BigInt(rnd(6)):sums[0]-theta+1n+BigInt(rnd(6));
   assert(q>0n);assert(q>sums[i%2]);sums[i%2]+=q;w.push(i%2===0?q:-q);
 }
 for(const x of schedules(n)){const ms=Math.floor(Math.log2(x));assert.equal(dot(w,x)>=theta,x!==0&&ms%2===0);ombChecks++;}
 for(const subset of schedules(n)){
  const a=schedules(n).filter(v=>(v&~subset)===0);
  const size=[...new Set(a.map(x=>dot(w,x)))].length,k=subset.toString(2).replace(/0/g,"").length;
  assert(size>=2**Math.ceil(k/2));subcubes++;
 }
}
console.log({Mtest,ombChecks,subcubes});
const row=N=>{
 const a=[1n];for(let j=1;j<=N;j++)a.push(a[j-1]*BigInt(N-j+1)/BigInt(j));return a;
};
let blindFibers=0,blindMoments=0,nonzeroTail=0,oddShift=0;
for(let k=1;k<=40;k++){
 const C=row(k),D=row(k+1);
 for(let a=0;a<=7;a++){
   const even=Array(k+2).fill(0n),odd=Array(k+2).fill(0n);
   for(let h=0;h<=k;h++){
     const p=(a+h)&1;
     even[h+p]+=C[h];odd[h+1-p]+=C[h];
   }
   for(let j=0;j<=k+1;j++){
     assert.equal(even[j]-odd[j],(a+j)%2?-D[j]:D[j]);
     if(a%2)oddShift++;
   }
   for(let d=0;d<=k;d++){
     assert.equal(even.reduce((v,c,j)=>v+(c-odd[j])*BigInt(a+j)**BigInt(d),0n),0n);blindMoments++;
   }
   for(let t=1;t<=k+1;t++){
     assert.equal(even.slice(t).reduce((v,c,j)=>v+c-odd[j+t],0n),(a+t)%2?-C[t-1]:C[t-1]);
     nonzeroTail++;
   }
   blindFibers++;
 }
}
console.log({blindFibers,blindMoments,nonzeroTail,oddShift});
