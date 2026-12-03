"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs");
const full=[[0,1,0],[0,2,0],[0,3,0],[1,2,1],[1,3,2],[2,3,3]];
const local=[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),power=n=>n>0&&(n&(n-1))===0;
function factors(n){n=Math.abs(n);let a=[];for(let p=2;p*p<=n;p++)if(n%p===0){a.push(p);while(n%p===0)n/=p;}if(n>1)a.push(n);return a;}
function translated(c,edges,raw){
 const s=k=>k?-1:1, mul=([,a,b,k],[v,x,y,r])=>[v,a+s(k)*x,b+s(k)*y,k^r],inv=([v,a,b,k])=>[v,-s(k)*a,-s(k)*b,k];
 const A=new Map();for(const [a,b,k] of edges){const [u,v,r]=raw[k];A.set(a+":"+b,[b,u,v,r]);A.set(b+":"+a,inv([a,u,v,r]));}
 function walk(a,W){const R=[a];for(const v of W){const k=A.get(a[0]+":"+v);assert(k);a=mul(a,k);R.push(a);}return R;}
 const C=walk([c.W[0],0,0,0],[...c.W.slice(1),c.W[0]]);assert.deepEqual(C.pop(),C[0]);assert(power(C.length));
 assert.equal(c.P.length,C.length+1);assert.equal(c.P[0],c.W[c.s]);
 const P=walk(C[c.s],c.P.slice(1)), h=mul(P.at(-1),inv(C[c.e])), Y=C.map(x=>mul(h,x));
 assert.deepEqual(Y[c.e],P.at(-1));const B=[...C,...P.slice(1,-1),...Y], L=[];
 assert.equal(new Set(B.map(x=>x.join(","))).size,B.length);
 for(let i=0;i<B.length;i++)for(let j=0;j<i;j++)if(B[i][0]===B[j][0]&&B[i][3]===B[j][3])L.push([B[i][1]-B[j][1],B[i][2]-B[j][2]]);
 return L;
}
function finite({p,t,found:f}){
 const N=8*p,F=(v,x,s)=>(v*p+x)*2+s,m=x=>(x%p+p)%p,G=[[0,0],[0,1],[1,1],[t,1]],adj=new Map();
 for(let x=0;x<p;x++)for(let s=0;s<2;s++)for(const [a,b,k] of full){const [u,r]=G[k],i=F(a,x,s),j=F(b,m(x+(s?-u:u)),s^r);adj.set(i*N+j,k);adj.set(j*N+i,-k);}
 const {a,b,path}=f;
 assert(power(a.length)&&power(b.length)&&power(a.length+b.length+2*(path.length-1)));
 const all=[...a,...b,...path.slice(1,-1)];assert(all.every(i=>Number.isInteger(i)&&i>=0&&i<N));assert.equal(new Set(all).size,all.length);
 assert(a.includes(path[0]));assert(b.includes(path.at(-1)));
 for(let i=1;i<path.length;i++)assert(adj.has(path[i-1]*N+path[i]));
 function exp(W){const z=[0,0,0];for(let j=0;j<W.length;j++){const k=adj.get(W[j]*N+W[(j+1)%W.length]);assert(k!==undefined);if(k)z[Math.abs(k)-1]+=Math.sign(k);}return z;}
 const x=exp(a),y=exp(b);assert.deepEqual(x,f.ea);assert.deepEqual(y,f.eb);for(let i=0;i<3;i++)for(let j=0;j<i;j++)assert.equal(x[i]*y[j],x[j]*y[i]);
}
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const {pair,single}=data;
assert.deepEqual(single.map(x=>x.swap),[false,true]);
for(const row of single){
 const g0=[0,0,0],A=[0,0,1],B=[1,0,0];
 const l=translated(row,local,row.swap?[g0,B,A]:[g0,A,B]);assert(l.every(([a,b])=>b===0&&a!==0&&factors(a).every(p=>p===2)));
}
assert.equal(pair.length,2);
const L=pair.map(c=>translated(c,full,[[0,0,0],[0,0,1],[1,0,1],[0,1,1]]));
const exc=new Set();
for(const list of L)for(const [a,b] of list)for(const p of factors(gcd(a,b)))if(p!==2)exc.add(p);
for(const [a,b] of L[0])for(const [u,v] of L[1]){
 const d=a*v-b*u;
 if(d===0){if(b!==0&&v!==0)assert(a===0||a===-b);}
 else for(const p of factors(d))if(p!==2)exc.add(p);
}
const lookup=new Map();for(const f of data.finite){finite(f);lookup.set(f.p+":"+f.t,f);}
let residual=0;
for(const p of exc)for(let t=2;t<p;t++)if(L.every(l=>l.some(([a,b])=>(a+b*t)%p===0))){assert(lookup.has(p+":"+t));residual++;}
console.log(JSON.stringify({tetraLocal:single.length,generic:pair.length,exceptionPrimes:[...exc].sort((a,b)=>a-b),residual,controls:data.finite.length}));
