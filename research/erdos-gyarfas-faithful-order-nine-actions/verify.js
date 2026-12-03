"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),E={"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]};
const mod=x=>(x%9+9)%9,power=x=>x>=4&&(x&(x-1))===0;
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


function phases(w){
 const E0=new Map(),Z=[0,0,0,0,0,0],q=9,k0=(x)=>(x%q+q)%q;
 const raw=[[...Z,0],[...Z,1],[1,0,0,0,0,0,w.t]];if(w.swap)[raw[1],raw[2]]=[raw[2],raw[1]];
 function rt(A,s){let a=A.slice();for(let k=0;k<k0(s);k++)a=a.map((v,i)=>(a[i-1]??0)-((i===0||i===3)?a[5]:0));return a;}
 function inv(x){return [...rt(x.slice(0,6).map(y=>-y),-x[6]),k0(-x[6])];}
 for(const [a,b,g] of E[w.name]){E0.set(a+":"+b,raw[g]);E0.set(b+":"+a,inv(raw[g]));}
 let A=Z.slice(),k=0;const P=[],C=[];for(let i=0;i<w.W.length;i++){
  const a=w.W[i],b=w.W[(i+1)%w.W.length],v=E0.get(a+":"+b),z=rt(v.slice(0,6),k);P.push([a,k,...A]);k=k0(k+v[6]);A=A.map((x,j)=>x+z[j]);
 }
 if(k||A.some(x=>x))throw Error("walk doesn't close");
 const test=new Set(),bad=new Set();
 function norm(a){let M=a.map((_,i)=>rt(a,i).map(BigInt));let d=1n,s=1n;
 for(let i=0;i<5;i++){
  let k=i;while(k<6&&M[k][i]===0n)k++;if(k===6)return 0;
  if(k!==i){[M[k],M[i]]=[M[i],M[k]];s=-s;}
  const a=M[i][i];for(let j=i+1;j<6;j++)for(let k=i+1;k<6;k++){const x=M[j][k]*a-M[j][i]*M[i][k];assert.equal(x%d,0n);M[j][k]=x/d;}d=a;
 }const b=s*M[5][5],n=Number(b<0n?-b:b);assert(Number.isSafeInteger(n));return n;}

 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(P[i][0]===P[j][0]&&P[i][1]===P[j][1]){
  const a=P[i].slice(2).map((x,k)=>x-P[j][k+2]),s=a.join(",");if(test.has(s))continue;test.add(s);C.push(a);
  let n=norm(a);if(!n)throw Error("collision");
  for(let d=2;d*d<=n;d++)if(n%d===0){if(d!==2&&d!==3)bad.add(d);while(n%d===0)n/=d;}if(n>1&&n!==2&&n!==3)bad.add(n);
 }
 return {w,C,bad:[...bad]};
}
const D=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),keys=new Set();let ic=0,rc=0;
for(const row of D){
 assert(!keys.has(row.k)&&row.charts.length);keys.add(row.k);let R=null;
 for(const w of row.charts){assert.equal([w.name,w.t,w.swap].join(":"),row.k);word(w);
  const p=phases(w);ic++;R=R===null?p.bad:R.filter(x=>p.bad.includes(x));}
 R.sort((a,b)=>a-b);assert.deepEqual(row.left,R);assert(R.every(p=>[19,37,73].includes(p)));
 const all=[];
 for(const p of R){
  const roots=[];for(let r=1;r<p;r++)if(BigInt(r)**9n%BigInt(p)===1n&&BigInt(r)**3n%BigInt(p)!==1n)roots.push(r);
  assert.equal(roots.length,6);for(const r of roots)all.push([p,r]);
 }
 assert.deepEqual(row.residue.map(({p,r})=>[p,r]),all);
 for(const {p,r,w} of row.residue){
  assert.equal([w.name,w.t,w.swap].join(":"),row.k);word(w);
  assert(phases(w).C.every(a=>a.reduceRight((x,y)=>(x*r+y)%p,0)!==0));rc++;
 }
}
for(const name of Object.keys(E))for(let t=0;t<9;t++)for(const s of [false,true])assert(keys.has([name,t,s].join(":")));
console.log(JSON.stringify({rows:keys.size,integral:ic,residue:rc}));
