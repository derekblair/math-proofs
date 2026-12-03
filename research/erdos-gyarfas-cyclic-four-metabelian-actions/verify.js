"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const E={"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]}, ladderBase=[[0,1,-1],[1,2,-1],[2,3,-1],[3,4,-1],[0,5,-1],[1,6,-1],[2,7,-1],[3,8,-1],[4,9,-1],[5,6,0],[6,7,1],[7,8,2],[8,9,3]], tetraBase=[[0,1,-1],[0,2,-1],[0,3,-1],[1,2,0],[1,3,1],[2,3,2]];
function rotor(p,r){const F=r===null?p*p:p,m=x=>(x%p+p)%p;
 const add=(x,y)=>r===null?m(x%p+y%p)+p*m(Math.floor(x/p)+Math.floor(y/p)):m(x+y);
 const neg=x=>r===null?m(-x%p)+p*m(-Math.floor(x/p)):m(-x);
 const rot=(x,k)=>{const a=x%p,b=Math.floor(x/p);if(r!==null){for(let j=0;j<k;j++)x=m(x*r);return x;}return k===0?x:k===1?m(-b)+p*a:k===2?neg(x):b+p*m(-a);};
 const angle=g=>g&3,x=g=>g>>2,comm=(g,h)=>add(x(g),rot(x(h),angle(g)))===add(x(h),rot(x(g),angle(h)));
 return {F,add,rot,angle,x,comm};
}
function roster(p,r,n){
 const {F,angle,x,comm}=rotor(p,r),out=[];let all=0;const row=[];
 function loop(i){
  if(i<n){for(let g=0;g<4*F;g++){row.push(g);loop(i+1);row.pop();}return;}
  const a=row.find(g=>angle(g)%2);if(a!==1)return;
  const b=row.find(g=>!comm(a,g));if(b===undefined||x(b)!==1)return;all++;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(!comm(row[i],row[j])){
   const a=angle(row[i]),b=angle(row[j]);if(a%2===0&&b%2===0)continue;
   const swap=a%2===0,k=swap?b:a,t=(swap?a:b)*k%4,rr=p===3?null:k===1?r:(p-r);
   const type=n===3?"tetra":["","ladder","barbell1","barbell2"][j-i],d=D[[type,t,swap].join(":")];
   const sigs=[1,3].flatMap(x=>[1,3].map(y=>[t*x*y%4,p===3?null:x===1?rr:p-rr]));
   if(sigs.every(([u,rr])=>{const d=D[[type,u,swap].join(":")];return !d.left.includes(p)||d.residual.some(a=>a.p===p&&a.r===rr&&a.w);}))return;
  }
  out.push(row.slice());
 }
 loop(0);return {all,out};
}
const mod=k=>(k%4+4)%4;
const power=x=>x>=4&&(x&(x-1))===0;
function word(w){
 const ed=[],A=[];for(const [a,b,k] of E[w.name]){const i=ed.length;ed.push([a,b,k],[b,a,-k]);(A[a]??=[]).push(i);(A[b]??=[]).push(i+1);}
 const paths=[];paths[0]=[];const Q=[0];for(let i=0;i<Q.length;i++){const u=Q[i];for(const e of A[u]){const [,v,k]=ed[e];if(!k&&!paths[v]){paths[v]=[...paths[u],e];Q.push(v);}}}
 assert.equal(Q.length,A.length);
 const reverse=p=>p.slice().reverse().map(x=>x^1),G=[];
 for(let i=0;i<ed.length;i++){const [u,v,k]=ed[i];if(k)G[k>0?k:-k+2]=[...paths[u],i,...reverse(paths[v])];}
 const vec=xs=>{const z=[0,0];for(const k of xs){assert(Number.isInteger(k)&&k>=1&&k<=4);z[(k-1)%2]+=k<=2?1:-1;}return z;};
 const [x,y]=[vec(w.x),vec(w.y)];assert.equal(x[0]*y[1],x[1]*y[0]);
 for(const p of [x,y])assert.equal(mod(w.swap?p[0]*w.t+p[1]:p[0]+p[1]*w.t),0);
 const h=w.x.flatMap(k=>G[k]),j=w.y.flatMap(k=>G[k]),S=[];
 for(const e of [...h,...j,...reverse(h),...reverse(j)])if(S.length&&(S.at(-1)^1)===e)S.pop();else S.push(e);
 let a=0,b=S.length-1;while(a<b&&S[a]===(S[b]^1)){a++;b--;}
 const Q2=S.slice(a,b+1);assert(power(Q2.length));assert.deepEqual(w.W,Q2.map(i=>ed[i][0]));
 for(let i=0;i<Q2.length;i++)assert.equal(ed[Q2[i]][1],ed[Q2[(i+1)%Q2.length]][0]);
}
function analyze(w){
 const ed=new Map(),g=[[0,0,0],[0,0,1],[1,0,w.t]],m=k=>(k%4+4)%4;
 function rt(a,b,k){return k===0?[a,b]:k===1?[-b,a]:k===2?[-a,-b]:[b,-a];}
 function inv([a,b,k]){return [...rt(-a,-b,m(-k)),m(-k)];}
 if(w.swap)[g[1],g[2]]=[g[2],g[1]];
 for(const[a,b,k]of E[w.name]){ed.set(a+":"+b,g[k]);ed.set(b+":"+a,inv(g[k]));}
 let x=0,y=0,k=0;const P=[];for(let i=0;i<w.W.length;i++){
  const a=w.W[i],b=w.W[(i+1)%w.W.length],v=ed.get(`${a}:${b}`),[u,z]=rt(v[0],v[1],k);P.push([a,x,y,k]);x+=u;y+=z;k=m(k+v[2]);
 }if(x||y||k)throw Error("nonclosed");
 const C=[],bad=new Set();
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(P[i][0]===P[j][0]&&P[i][3]===P[j][3]){
  const a=P[i][1]-P[j][1],b=P[i][2]-P[j][2];let n=a*a+b*b;if(!n)throw Error("same");C.push([a,b]);
  for(let p=2;p*p<=n;p++)if(n%p===0){if(p!==2)bad.add(p);while(n%p===0)n/=p;}if(n>1&&n!==2)bad.add(n);
 }
 return {w,C,bad:[...bad]};
}
function checkFinite(z){
 const {p,r,n,R,found}=z,{F:field,add,rot}=rotor(p,r);
 const F=(v,x,s)=>(v*field+x)*4+s,base=n===4?ladderBase:tetraBase,N=(n===4?10:4)*field*4,adj=new Map();
 for(let x=0;x<field;x++)for(let s=0;s<4;s++)for(const [u,v,k] of base){
  const g=k<0?0:R[k], y=add(x,rot(g>>2,s)),a=F(u,x,s),b=F(v,y,(s+(g&3))%4);adj.set(a*N+b,k+2);adj.set(b*N+a,-k-2);
 }
 const {x,y,P,e}=found;
 assert(power(x.length)&&power(y.length)&&power(x.length+y.length+2*(P.length-1)));
 const all=[...x,...y,...P.slice(1,-1)];assert(all.every(i=>Number.isInteger(i)&&i>=0&&i<N));assert.equal(new Set(all).size,all.length);
 assert(x.includes(P[0]));assert(y.includes(P.at(-1)));
 for(let j=1;j<P.length;j++)assert(adj.has(P[j-1]*N+P[j]));
 function exp(w){const z=[0,0,0,0];for(let i=0;i<w.length;i++){const k=adj.get(w[i]*N+w[(i+1)%w.length]);assert(k!==undefined);if(Math.abs(k)>1)z[Math.abs(k)-2]+=Math.sign(k);}return z;}
 const a=exp(x),b=exp(y);assert.deepEqual(e,[a,b]);for(let i=0;i<4;i++)for(let j=0;j<i;j++)assert.equal(a[i]*b[j],a[j]*b[i]);
}
const D={};let local=0,residue=0;
for(const row of JSON.parse(fs.readFileSync(process.argv[2],"utf8"))){
 assert(!D[row.k]);let left=null;assert(row.charts.length);
 for(const w of row.charts){assert.equal([w.name,w.t,w.swap].join(":"),row.k);word(w);const b=analyze(w);local++;left=left===null?b.bad:left.filter(p=>b.bad.includes(p));}
 assert.deepEqual(left.sort((a,b)=>a-b),row.left);assert(left.every(p=>p===3||p===5));
 const seen=new Set();for(const {p,r,w} of row.residual){
  assert(left.includes(p));assert(p===3?r===null:r===2||r===3);
  assert.equal([w.name,w.t,w.swap].join(":"),row.k);word(w);const b=analyze(w);
  assert(b.C.every(([a,b])=>r===null?(a%p!==0||b%p!==0):(a+b*r)%p!==0));
  const v=p+":"+r;assert(!seen.has(v));seen.add(v);residue++;
 }
 D[row.k]=row;
}
for(const name of Object.keys(E))for(let t=0;t<4;t++)for(const s of [false,true])assert(D[[name,t,s].join(":")]);
const key=(p,r,n,R)=>[p,r,n,...R].join(":");
const known=new Set();
for(const z of process.argv.slice(3).flatMap(path=>JSON.parse(fs.readFileSync(path,"utf8")))){const k=key(z.p,z.r,z.n,z.R);assert(!known.has(k));known.add(k);checkFinite(z);}
const groups=[];let exact=0;
for(const [p,r] of [[3,null],[5,2],[5,3]])for(const n of [3,4]){
 const a=roster(p,r,n);groups.push([p,r,n,a.all,a.out.length]);for(const R of a.out)assert(known.has(key(p,r,n,R)));exact+=a.out.length;
}
assert.equal(known.size,exact);
console.log(JSON.stringify({local,residue,finite:exact,groups}));
