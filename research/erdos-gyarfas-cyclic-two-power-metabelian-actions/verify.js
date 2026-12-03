"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),E={"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]};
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


function maxPowerOfTwo(m){if(!m)return 0n;let z=1n;while(m%2n===0n){m/=2n;z*=2n;}return z;}
function divs(n){let a=[];for(let k=16;k<=n;k*=2)if(n%k===0)a.push(k);return a;}
function primeList(n){
 if(n<0n)n=-n;if(n===0n)throw Error("zero resultant");
 const a=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n))if(n%p===0n){if(p!==2n)a.push(Number(p));while(n%p===0n)n/=p;}
 if(n>1n&&n!==2n)a.push(Number(n));if(a.some(p=>p>5000000))throw Error("prime outside audit cap");return a;
}
function gcdMod(a,b,p) {
 const mod=n=>(n%p+p)%p, trim=x=>{x=x.map(mod);while(x.length&&!x.at(-1))x.pop();return x;};
 const inverse=x=>{let a=1,b=0,e=x,f=p;while(f){const q=Math.floor(e/f);[e,f]=[f,e-q*f];[a,b]=[b,a-q*b];}if(e!==1)throw Error("nonunit");return mod(a);};
 function rem(a,b){a=trim(a);const t=inverse(b.at(-1));for(let i=a.length-1;i>=b.length-1;i--){const z=a[i]*t%p;for(let j=0;j<b.length;j++)a[i-b.length+1+j]=mod(a[i-b.length+1+j]-z*b[j]);}return trim(a);}
 a=trim(a);b=trim(b);while(b.length)[a,b]=[b,rem(a,b)];
 if(!a.length)return a;const z=inverse(a.at(-1));return a.map(x=>x*z%p);
}
function rootOrders(g,p){
 const d=g.length-1;if(d<=0)return [];
 let cap=BigInt(1);for(let f=1;f<=d;f++){const c=maxPowerOfTwo(BigInt(p)**BigInt(f)-1n);if(c>cap)cap=c;}
 const m=a=>(a%p+p)%p;
 function mul(a,b){if(!a.length||!b.length)return [];const z=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]=m(z[i+j]+a[i]*b[j]);
  for(let i=z.length-1;i>=d;i--){const c=z[i];for(let j=0;j<=d;j++)z[i-d+j]=m(z[i-d+j]-c*g[j]);}
  z.length=Math.min(z.length,d);while(z.length&&!z.at(-1))z.pop();return z;
 }
 function pow(n){let z=[1],a=[0,1];while(n){if(n&1n)z=mul(z,a);a=mul(a,a);n>>=1n;}return z;}
 const found=[];for(let q=16n;q<=cap;q*=2n){const a=pow(q/2n);a[0]=m((a[0]??0)+1);if(gcdMod(a,g,p).length>1){if(q>BigInt(Number.MAX_SAFE_INTEGER))throw Error("unsafe order");found.push(Number(q));}}
 return found;
}
function badPair(x,y){
 const a=new Set();
 for(const u of x)for(const v of y){
  const det=resultant(u,v);if(det===0n)return null;
  for(const p of primeList(det)){const g=gcdMod(u.map(Number),v.map(Number),p);for(const q of rootOrders(g,p))a.add(q);}
 }
 return [...a].sort((x,y)=>x-y);
}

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
const payload=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));let generic=0,slopeCount=0,singleCharts=0,pairedCharts=0,maxAngle=0,maxCyclo=0,options=0;
assert.deepEqual(Object.keys(payload).sort(),Object.keys(E).sort());
for(const [name,entry] of Object.entries(payload)){
 const w=entry.generic;assert.equal(w.name,name);wordCheck(w);
 const a=symbolic(w);assert(a.closed&&a.nonfact===0);generic++;const needed=new Set();
 for(const v of a.bad){const [u,b,sg]=v.split(",").map(Number);assert(sg===1||sg===-1);
  if(!b){assert(Math.abs(u)<8&&u!==0);continue;}
  assert((b===1||b===-1)&&sg===1);needed.add("1,"+(-u*Math.sign(b)));
 }
 assert.deepEqual([...needed].sort(),Object.keys(entry.slopes).sort());
 for(const [s,alts] of Object.entries(entry.slopes)){
  slopeCount++;const [u,v]=s.split(",").map(Number);assert.equal(u,1);
  let bad=null;
  for(const W of alts){
   options++;const A=[],badHere=new Set();
   for(const w of W){
    assert.equal(w.name,name);wordCheck(w,u,v);const a=cond(w,u,v);assert.equal(a.contents.length,0);
    for(const k of [...a.angular,...a.used])for(const m of largeDivisors(k))badHere.add(m);
    maxAngle=Math.max(maxAngle,a.angularMax);maxCyclo=Math.max(maxCyclo,...a.used);A.push(a);
   }
   if(A.length===1){assert.deepEqual(A[0].product,[1n]);singleCharts++;}
   else{assert.equal(A.length,2);for(const m of largeBadPair(A[0].noncyclo,A[1].noncyclo))badHere.add(m);pairedCharts++;}
   bad=bad===null?[...badHere]:bad.filter(q=>badHere.has(q));
  }
  assert.deepEqual(bad,[]);
 }
}
console.log(JSON.stringify({generic,slopeCount,options,singleCharts,pairedCharts,maxAngle,maxCyclo}));

