'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const E={"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]};
function symbolic(w) {
 const map=new Map();for(const [a,b,k] of E[w.name]){map.set(`${a},${b}`,k);map.set(`${b},${a}`,k?k+2:0);}
 const key=(x,y)=>`${x},${y}`, dec=s=>s.split(",").map(Number), lex=([x,y],[u,v])=>x-u||y-v;
 function move(f,k,v){const a=(f.get(k)??0)+v;if(a)f.set(k,a);else f.delete(k);}
 const fm=new Map();
 function factors(f,n=0){
  if(f.size===0)return null;
  if(f.size===1){const v=Math.abs(f.values().next().value);return (v&(v-1))?null:[];}
  if(n>9)return null;
  const id=[...f].sort(([a],[b])=>lex(dec(a),dec(b))).map(([z,v])=>`${z}:${v}`).join(";");if(fm.has(id))return fm.get(id);
  const mon=[...f.keys()].map(dec).sort(lex),[x,y]=mon[0],ds=new Set();for(let i=0;i<mon.length;i++)for(let j=0;j<i;j++)ds.add(key(mon[i][0]-mon[j][0],mon[i][1]-mon[j][1]));
  for(const d of ds){const [dx,dy]=dec(d);
   for(const sg of [1,-1]){
    const a=new Map(f), b=new Map();let count=0;
    while(a.size&&count++<50){
     const [s,c]=[...a].reduce((p,r)=>lex(dec(p[0]),dec(r[0]))<0?r:p),[i,j]=dec(s);
     const t=key(i-dx,j-dy);if(lex([i-dx,j-dy],[x,y])<0)break;
     move(a,s,-c);move(a,t,sg*c);move(b,t,c);
    }
    if(a.size===0){const fac=factors(b,n+1);if(fac){const ret=[[dx,dy,sg],...fac];fm.set(id,ret);return ret;}}
   }
  }
  fm.set(id,null);return null;
 }
 const C=[];let a=0,b=0,p=new Map();
 for(let i=0;i<w.W.length;i++){
  const u=w.W[i],v=w.W[(i+1)%w.W.length],g=map.get(`${u},${v}`);C.push([u,a,b,new Map(p)]);if(g===0)continue;
  const k=(g-1)%2+1,z=g>2?-1:1;
  if(k===1)a+=z;else if(z===1){move(p,key(a,b),1);b++;}else{b--;move(p,key(a,b),-1);}
 }
 if(a||b||p.size)return {closed:false,a,b,p:[...p]};
 const bad=new Set(),hints=new Set();let nonfact=0,eq=0,zeros=0;
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++)if(C[i][0]===C[j][0]){
  const dx=C[i][1]-C[j][1],dy=C[i][2]-C[j][2];
  if(dx||dy){bad.add([dx,dy,1].join(","));continue;}
  eq++;const f=new Map(C[i][3]);for(const [k,c] of C[j][3])move(f,k,-c);const k=factors(f);
  if(!k){nonfact++;if(!f.size)zeros++;hints.add([...f].sort().map(x=>x.join(":")).join(";"));}else for(const [x,y,sg] of k)bad.add([x,y,sg].join(","));
 }
 return {closed:true,bad:[...bad],nonfact,eq,zero:zeros,hints:[...hints].slice(0,8)};
}

function obs(w,U,V) {
 const m=new Map();
 for(const [a,b,k] of E[w.name]){m.set(a+":"+b,k);m.set(b+":"+a,-k);}
 const C=[];let ang=0,p=new Map();
 function plus(f,k,d){const a=(f.get(k)??0)+d;if(a)f.set(k,a);else f.delete(k);}
 for(let i=0;i<w.W.length;i++){
  const a=w.W[i],b=w.W[(i+1)%w.W.length],k=m.get(a+":"+b);if(k===undefined)throw Error("bad edge");
  C.push([a,ang,new Map(p)]);
  if(k===1)ang+=U;else if(k===-1)ang-=U;else if(k===2){plus(p,ang,1);ang+=V;}else if(k===-2){ang-=V;plus(p,ang,-1);}
 }
 if(ang||p.size)throw Error("open cycle");
 const diff=new Set(); let angularMax=0,zero=0;const angular=new Set();
 for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){
  if(C[i][0]!==C[j][0])continue;
  if(C[i][1]!==C[j][1]){angularMax=Math.max(angularMax,Math.abs(C[i][1]-C[j][1]));angular.add(Math.abs(C[i][1]-C[j][1]));continue;}
  const f=new Map(C[i][2]);for(const [k,d] of C[j][2])plus(f,k,-d);if(!f.size){zero++;continue;}
  const lo=Math.min(...f.keys()),hi=Math.max(...f.keys()),sg=Math.sign(f.get(hi));
  diff.add(Array.from({length:hi-lo+1},(_,j)=>(f.get(lo+j)??0)*sg).join(","));
 }
 return {polys:[...diff].map(x=>x.split(",").map(BigInt)),angularMax,angular:[...angular],zero};
}
const trim=a=>{const v=a.slice();while(v.length&&v.at(-1)===0n)v.pop();return v;};
function ngcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b];}return a;}
const content=a=>a.reduce(ngcd,0n);
const primitive=a=>{a=trim(a);const n=content(a);if(n===0n)return [];return a.map(x=>x/(a.at(-1)>0n?n:-n));};
function pmul(a,b){const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c);}
function divmon(a,b){const c=a.slice(),q=Array(Math.max(0,a.length-b.length+1)).fill(0n);for(let i=c.length-1;i>=b.length-1;i--){const x=c[i];q[i-b.length+1]=x;for(let j=0;j<b.length;j++)c[i-b.length+1+j]-=x*b[j];}return c.some(x=>x)?null:trim(q);}
function gcd(a,b){a=primitive(a);b=primitive(b);while(b.length){let c=a;while(c.length>=b.length&&c.length){
 const d=c.length-b.length,p=c.at(-1),q=b.at(-1);c=primitive(c.map((x,i)=>q*x-p*(b[i-d]??0n)));
 }[a,b]=[b,c];}return a;}
const cy=[[]];for(let i=1;i<=40;i++){let c=Array(i+1).fill(0n);c[0]=-1n;c[i]=1n;for(let j=1;j<i;j++)if(i%j===0){c=divmon(c,cy[j]);if(!c)throw Error("cyclo");}cy.push(c);}
function noncyclo(a){let b=primitive(a);for(let j=1;j<cy.length;j++){while(b.length>=cy[j].length){const q=divmon(b,cy[j]);if(q===null)break;b=q;}}return primitive(b);}
function cond(w,U,V){const a=obs(w,U,V);if(a.zero)throw Error("zero");const v=new Map(),contents=new Set(),used=new Set();for(const x of a.polys){
 let c=content(x);while(c&&c%2n===0n)c/=2n;if(c>1n)contents.add(c.toString());
 let y=primitive(x);for(let j=1;j<cy.length;j++)while(y.length>=cy[j].length){const q=divmon(y,cy[j]);if(q===null)break;y=q;used.add(j);}if(y.length>1)v.set(y.join(","),y);
 }return {...a,contents:[...contents],used:[...used],noncyclo:[...v.values()],product:[...v.values()].reduce(pmul,[1n])};}

function resultant(a,b){
 const m=a.length-1,n=b.length-1,T=Array.from({length:m+n},()=>Array(m+n).fill(0n));if(m+n===0)return 1n;
 for(let i=0;i<n;i++)for(let j=0;j<=m;j++)T[i][i+j]=a[m-j];
 for(let i=0;i<m;i++)for(let j=0;j<=n;j++)T[n+i][i+j]=b[n-j];
 let d=1n,s=1n;
 for(let i=0;i<T.length-1;i++){const k=T.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return 0n;if(k!==i){[T[k],T[i]]=[T[i],T[k]];s=-s;}
  const x=T[i][i];for(let j=i+1;j<T.length;j++)for(let k=i+1;k<T.length;k++){const a=T[j][k]*x-T[j][i]*T[i][k];assert.equal(a%d,0n);T[j][k]=a/d;}d=x;
 }
 return s*T.at(-1).at(-1);
}
function factorsBig(n){n=n<0n?-n:n;assert(n>0n);const ps=[];for(let k=2n;k*k<=n;k++)if(n%k===0n){ps.push(Number(k));while(n%k===0n)n/=k;}if(n>1n)ps.push(Number(n));assert(ps.every(Number.isSafeInteger));return ps;}



function wordCheck(w,U,V){
 const edges=[],A=[];
 function add(x,y,k){const i=edges.length;edges.push([x,y,k],[y,x,-k]);(A[x]??=[]).push(i);(A[y]??=[]).push(i+1);}
 for(const e of E[w.name])add(...e);
 const paths=[];paths[0]=[];const Q=[0];for(let i=0;i<Q.length;i++){
  const u=Q[i];for(const e of A[u]){const [,v,k]=edges[e];if(k===0&&!paths[v]){paths[v]=[...paths[u],e];Q.push(v);}}
 }
 assert.equal(Q.length,A.length);
 const invWord=t=>t.slice().reverse().map(x=>x^1),raw=new Map();
 for(let i=0;i<edges.length;i++){const [a,b,k]=edges[i];if(k)raw.set(k>0?k:k===-1?3:4,[...paths[a],i,...invWord(paths[b])]);}
 function rawCheck(xs){
  const a=[0,0];assert(xs.length>0);
  for(const i of xs){assert(Number.isInteger(i)&&i>=1&&i<=4);a[(i-1)%2]+=i<=2?1:-1;}
  if(U===undefined)assert.deepEqual(a,[0,0]);else assert.equal(U*a[0]+V*a[1],0);
  return xs.flatMap(i=>raw.get(i));
 }
 const x=rawCheck(w.x),y=rawCheck(w.y),d=[...x,...y,...invWord(x),...invWord(y)],p=[];
 for(const e of d){if(p.length&&e===(p.at(-1)^1))p.pop();else p.push(e);}
 let a=0,b=p.length-1;while(a<b&&p[a]===(p[b]^1)){a++;b--;}
 const cyc=p.slice(a,b+1);assert([32,64,128,256].includes(cyc.length));assert.deepEqual(w.W,cyc.map(i=>edges[i][0]));
 for(let i=0;i<cyc.length;i++)assert.equal(edges[cyc[i]][1],edges[cyc[(i+1)%cyc.length]][0]);
}



function largeDivisors(n){
 if(!Number.isSafeInteger(n)||n>10000000)throw Error("order search cap");
 const a=new Set(); for(let d=1;d*d<=n;d++)if(n%d===0){if(d>=16)a.add(d);if(n/d>=16)a.add(n/d);}return [...a];
}
function largeBadPair(x,y){
 const a=new Set();for(const u of x)for(const v of y){
  const det=resultant(u,v);assert.notEqual(det,0n);
  for(const p of primeList(det)){
   const g=gcdMod(u.map(Number),v.map(Number),p),d=g.length-1;
   for(let i=1;i<=d;i++)for(const n of largeDivisors(p**i-1)){
    assert(n<cy.length);if(gcdMod(g,cy[n].map(Number),p).length>1)a.add(n);
   }
  }
 }
 return [...a];
}

const PHI={10:[1,-1,1,-1],12:[1,0,-1,0],14:[1,-1,1,-1,1,-1],15:[1,-1,0,1,-1,1,0,-1]};
const gcdNum=(a,b)=>b?gcdNum(b,a%b):Math.abs(a),dyadic=n=>n>=4&&(n&(n-1))===0;
function norm(a,rot){const T=a.map((_,j)=>rot(a,j).map(BigInt));let d=1n;
 for(let i=0;i<T.length-1;i++){const k=T.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return 0n;if(k!==i)[T[i],T[k]]=[T[k],T[i]];const c=T[i][i];for(let j=i+1;j<T.length;j++)for(let k=i+1;k<T.length;k++){const x=T[j][k]*c-T[j][i]*T[i][k];assert.equal(x%d,0n);T[j][k]=x/d;}d=c;}const z=T.at(-1).at(-1);return z<0n?-z:z;}
function factors(n){const P=[];for(let p=2n;p*p<=n;p++)if(n%p===0n){P.push(Number(p));while(n%p===0n)n/=p;}if(n>1n)P.push(Number(n));return P;}
function testBar(r,c){
 const {m,u,t}=r,phi=PHI[m],mod=x=>(x%m+m)%m,A=Array(phi.length).fill(0),B=A.slice();B[0]=1;
 function rot(a,j){let v=a;for(let i=0;i<mod(j);i++){const u=v.at(-1);v=phi.map((p,k)=>(v[k-1]??0)-p*u);}return v;}
 const mul=([,a,i],[v,b,j])=>[v,rot(b,i).map((x,k)=>x+a[k]),mod(i+j)],inv=([v,a,i])=>[v,rot(a.map(x=>-x),-i),mod(-i)];
 const eq=(x,y)=>x[0]===y[0]&&x[2]===y[2]&&x[1].every((v,i)=>v===y[1][i]);
 const G=[[0,A,0],[0,A,u],[0,B,t]],e=new Map();for(const [a,b,k] of E.tetra){const u=G[k].slice();u[0]=b;e.set(a+':'+b,u);const v=inv(u);v[0]=a;e.set(b+':'+a,v);}
 function walk(v,w){const A=[v];for(const b of w){const x=e.get(v[0]+':'+b);assert(x);A.push(v=mul(v,x));}return A;}
 const {C,P,s,j}=c,D=C.length;assert(dyadic(D)&&P.length===D+1&&P[0]===C[s]&&P[D]===C[j]);
 const X=walk([C[0],A,0],[...C.slice(1),C[0]]);assert(eq(X.pop(),X[0]));const Y=walk(X[s],P.slice(1)),h=mul(Y[D],inv(X[j])),Z=X.map(a=>mul(h,a));assert(eq(Y[D],Z[j]));
 const phase=[...X,...Y.slice(1,D),...Z];assert.equal(new Set(phase.map(([u,a,k])=>[u,...a,k].join(','))).size,phase.length);
 const Bset=new Set(),seen=new Set();for(let i=0;i<phase.length;i++)for(let j=0;j<i;j++)if(phase[i][0]===phase[j][0]&&phase[i][2]===phase[j][2]){
  const a=phase[i][1].map((v,k)=>v-phase[j][1][k]);const s=a.join(',');if(seen.has(s))continue;seen.add(s);const r=norm(a,rot);assert(r>0n);
  for(const p of factors(r)){assert(Number.isSafeInteger(p));if(p!==2&&m%p!==0)Bset.add(p);}
 }return Bset;
}
const data=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));wordCheck(data.generic);const gen=symbolic(data.generic);assert(gen.closed&&gen.nonfact===0);
function genericWorks(m,u,t){return gen.bad.every(v=>{const [a,b,s]=v.split(',').map(Number),r=(u*a+t*b)%m;return s===1?r!==0:m%2!==0||(r+m)%m!==m/2;});}
const seen=new Set();let bars=0,generic=0,special=0;
const expected=[];for(const m of [10,12,14,15]){for(let t=0;t<m;t++)expected.push([m,1,t].join(':'));for(let u=2;u<m;u++)if(m%u===0)for(let t=1;t<m;t++)if(gcdNum(gcdNum(u,t),m)===1&&gcdNum(t,m)>1)expected.push([m,u,t].join(':'));}
for(const row of data.bars){const k=[row.m,row.u,row.t].join(':');assert(!seen.has(k));seen.add(k);
 if(row.C.length){let b=null;for(const c of row.C){const x=testBar(row,c);b=b===null?[...x]:b.filter(p=>x.has(p));bars++;}assert.deepEqual(b,[]);continue;}
 if(genericWorks(row.m,row.u,row.t)||genericWorks(row.m,row.t,row.u)){generic++;continue;}
 assert(row.m===15&&row.u===1&&[3,4].includes(row.t));const a=data.special[row.t];wordCheck(a,1,row.t);const x=cond(a,1,row.t);assert.deepEqual(x.contents,[]);assert.deepEqual(x.product,[1n]);assert([...x.angular,...x.used].every(v=>v%15!==0));special++;
}
assert.deepEqual([...seen].sort(),expected.sort());
console.log(JSON.stringify({rows:seen.size,integralTranslatedBarbells:bars,genericFallbacks:generic,integerSlopeFallbacks:special}));
