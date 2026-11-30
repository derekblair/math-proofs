"use strict";
const lc=p=>{
 const seen=Array(p.length).fill(false),ret=[];
 for(let i=0;i<p.length;i++)if(!seen[i]){let r=[],x=i;while(!seen[x]){seen[x]=true;r.push(x);x=p[x];}if(x!==i)throw Error("not perm");ret.push(r);}
 return ret;
};
function orientation(F,n,omit=false) {
 const H=Array.from({length:n},(_,i)=>(i+1)%n), counts=[],fac=[];
 for(let mask=0;mask<(1<<F.length);mask++){
   const f=[],inv=[],signs=[];
   for(let j=0;j<F.length;j++){const c=F[j],s=mask>>j&1?-1:1;signs.push(s);for(let i=0;i<c.length;i++){let u=c[i],v=c[(i+c.length+s)%c.length];f[u]=v;inv[v]=u;}}
   const T=lc(H.map(v=>inv[v])); counts.push(T.length);if(omit)continue;
   const cycles=[];
   for(let m=1;m<(1<<T.length)-1;m++){const v=H.slice();for(let j=0;j<T.length;j++)if(m>>j&1)for(const i of T[j])v[i]=f[i];cycles.push(lc(v).map(p=>p.length).join("+"));}
   fac.push({signs,T,cycles});
 }
 return {counts,fac,allBad:fac.every(x=>!x.cycles.includes(String(n)))};
}
function alternate(F,n){
 const A=Array.from({length:n},(_,i)=>[(i+1)%n,(i+n-1)%n]);
 for(const c of F)for(let i=0;i<c.length;i++){let u=c[i],v=c[(i+1)%c.length];A[u].push(v);A[v].push(u);}
 function go(v,used,path){
  if(path.length===n){if(!A[v].includes(0))return null;if(path.every((x,i)=>x===i||x===(n-i)%n)&&path.every((x,i)=>x===i) || path.every((x,i)=>x===(n-i)%n))return null;return path;}
  for(const u of A[v])if(!(used>>u&1)){let a=go(u,used|1<<u,path.concat(u));if(a)return a;}
  return null;
 }
 return go(0,1,[0]);
}
function enumParts(parts,limit=Infinity){
 const n=parts.reduce((a,b)=>a+b,0),full=(1<<n)-1,e=Array.from({length:n},(_,i)=>full^(1<<i|1<<((i+1)%n)|1<<((i+n-1)%n)));
 let test=0,poor=0,first=null,fs=[];
 function visit(left,rem){
  if(test>=limit)return;
  if(!left){test++;const x=orientation(fs,n);if(x.allBad){poor++;if(!first)first={F:fs.map(p=>p.slice()),detail:x,alternate:alternate(fs,n)};}return;}
  const start=31-Math.clz32(left&-left);
  for(const len of new Set(rem)){
   let ix=rem.indexOf(len),rest=rem.slice(0,ix).concat(rem.slice(ix+1)),path=[start];
   function extend(v,unused){
    if(test>=limit)return;
    if(path.length===len){if(path[1]<v&&(e[v]>>start&1)){fs.push(path.slice());visit(unused,rest);fs.pop();}return;}
    for(let m=e[v]&unused;m;){let b=m&-m;m^=b;let w=31-Math.clz32(b);path.push(w);extend(w,unused^b);path.pop();}
   }
   extend(start,left^(1<<start));
  }
 }
 visit(full,parts);return {parts,n,test,poor,first};
}

const FH=[[0,2,4],[1,3,7],[5,8,6,9]], C=[0,1,2,3,4,5,6,7,8,9], alternateC=[0,1,2,3,4,5,8,7,6,9];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mod=(t,m)=>(t%m+m)%m;
const weights=new Map(C.map((u,i)=>[u+","+C[(i+1)%C.length],4]));
for(const [u,v] of [[0,2],[1,3],[8,6]])weights.set(u+","+v,1);
const voltage=(u,v)=>(weights.get(u+","+v)??0)-(weights.get(v+","+u)??0);
const n=10;
function perm(cycles,m,signs){
 const a=Array(n*m);
 for(let z=0;z<cycles.length;z++){
  const c=cycles[z];for(let j=0;j<c.length;j++){let u=c[j],v=c[mod(j+signs[z],c.length)];
   for(let t=0;t<m;t++)a[u*m+t]=v*m+mod(t+voltage(u,v),m);}
 }
 return a;
}
function liftAudit(m){
 const h=perm([C],m,[1]), alt=perm([alternateC],m,[1]);
 if(lc(h).length!==1||lc(alt).length!==1||h.every((u,i)=>alt[i]===u))
   throw Error("lifted Hamilton witness");
 for(let mask=0;mask<8;mask++){
  const f=perm(FH,m,[0,1,2].map(i=>mask>>i&1?-1:1)), inv=Array(n*m);
  f.forEach((v,u)=>inv[v]=u);
  if(lc(f).length!==3)throw Error("factor split");
  const T=lc(h.map(v=>inv[v]));
  if(T.length!==2)throw Error("incidence factor count");
  for(const group of T){
   const p=h.slice();for(const u of group)p[u]=f[u];
   if(lc(p).length<=1)throw Error("new directed Hamilton cycle");
  }
 }
}
function run(){
 const lengths=orientation(FH,n);
 if(!lengths.allBad||!lengths.counts.every(c=>c===2))throw Error("base obstruction");
 const edge=(p,u,v)=>p.some((x,i)=>x===u&&(p[(i+1)%p.length]===v||p[(i+p.length-1)%p.length]===v));
 if(alternateC.some((u,i)=>{const v=alternateC[(i+1)%n];return !edge(C,u,v)&&!FH.some(f=>edge(f,u,v));}))throw Error("bad alternate");
 const mTests=[];
 for(let m=1;m<=211;m++)if(Array.from({length:43},(_,i)=>i+1).every(d=>gcd(m,d)===1)){liftAudit(m);mTests.push(m);}
 const exact=[[3,4],[3,6],[4,5],[3,3,4]].map(p=>enumParts(p));
 if(exact.map(o=>o.test).join()!=="7,390,351,525"||exact.map(o=>o.poor).join()!=="0,0,0,25")throw Error("minimality controls");
 console.log(JSON.stringify({base:FH,switches:lengths.fac.map(f=>f.cycles),moduli:mTests.length,maxModulus:mTests.at(-1),enumerated:exact.map(o=>({parts:o.parts,graphs:o.test,obstructions:o.poor}))},null,2));
}
run();
function joinedBase(r) {
 const n=10*r,C=Array.from({length:n},(_,i)=>i),F=[],D=[];
 // These helper permutations are used as undirected cycles as well.
 for(let block=0;block<r;block++){
  for(const cy of FH)F.push(cy.map(i=>10*block+i));
  D.push(...alternateC.map(i=>10*block+i));
 }
 const w=new Map(C.map((u,i)=>[u+","+C[(i+1)%n],4]));
 for(let block=0;block<r;block++)for(const [x,y] of [[0,2],[1,3],[8,6]])w.set((10*block+x)+","+(10*block+y),1);
 const voltage=(x,y)=>(w.get(x+","+y)??0)-(w.get(y+","+x)??0);
 function perm(cycles,m,signs){
   const p=Array(n*m);
   for(let z=0;z<cycles.length;z++)for(let i=0;i<cycles[z].length;i++){
    const c=cycles[z],u=c[i],v=c[mod(i+signs[z],c.length)];
    for(let a=0;a<m;a++)p[u*m+a]=v*m+mod(a+voltage(u,v),m);
   }
   return p;
 }
 return {C,F,D,perm,n};
}
function auditJoined(r,m,samples){
 const {C,F,D,n,perm}=joinedBase(r), total=n*m;
 const h=perm([C],m,[1]),d=perm([D],m,[1]);
 if(lc(h).length!==1||lc(d).length!==1)throw Error("joined witnesses");
 let z=319276521;
 function rand(){z^=z<<13;z^=z>>>17;z^=z<<5;return z>>>0;}
 let checked=0;
 for(let q=0;q<samples;q++){
  const mask=samples===(1<<(3*r))?q:rand();
  const signs=F.map((_,i)=>mask>>i&1?-1:1), f=perm(F,m,signs), inv=Array(total);
  f.forEach((v,u)=>inv[v]=u);
  const groups=lc(h.map(v=>inv[v]));if(groups.length!==r+1||lc(f).length!==3*r)throw Error("wrong component counts");
  for(let b=1;b<1<<groups.length;b++){
   const p=h.slice();
   for(let i=0;i<groups.length;i++)if(b>>i&1)for(const j of groups[i])p[j]=f[j];
   if(lc(p).length===1)throw Error("directed alternate");
   checked++;
  }
 }
 return {r,m,samples,switchedFactors:checked,vertices:total};
}
function twiceRemovedConnectivity(r,m) {
 const {C,F,n,perm}=joinedBase(r), total=n*m;
 const p=perm([C],m,[1]),q=perm(F,m,F.map(()=>1)), edges=[...p.map((v,u)=>[u,v]),...q.map((v,u)=>[u,v])];
 const g=Array.from({length:total},()=>[]);
 edges.forEach(([u,v],i)=>{g[u].push([v,i]);g[v].push([u,i]);});
 if(g.some(a=>a.length!==4||new Set(a.map(x=>x[0])).size!==4))throw Error("not simple quartic");
 let count=0;
 for(let i=0;i<edges.length;i++)for(let j=i+1;j<edges.length;j++){
  const seen=new Uint8Array(total),stack=[0];seen[0]=1;
  for(let k=0;k<stack.length;k++)for(const [v,t] of g[stack[k]])if(t!==i&&t!==j&&!seen[v]){seen[v]=1;stack.push(v);}
  if(stack.length!==total)throw Error("2-edge cut");
  count++;
 }
 return count;
}
const checked=[auditJoined(1,53,8),auditJoined(2,101,64),auditJoined(3,151,16),auditJoined(5,251,8)];
let baseMin=Infinity;
const fullBase=[C,...FH].flatMap(c=>c.map((u,i)=>[u,c[(i+1)%c.length]]));
for(let q=1;q<1023;q++)baseMin=Math.min(baseMin,fullBase.filter(([u,v])=>(q>>u&1)!==(q>>v&1)).length);
if(baseMin!==4)throw Error("base cut census");
console.log({checked,baseMin,cutTests:twiceRemovedConnectivity(1,3)+twiceRemovedConnectivity(2,3)+twiceRemovedConnectivity(3,3)});
