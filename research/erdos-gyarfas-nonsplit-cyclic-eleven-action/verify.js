"use strict";
const fs=require("node:fs"), assert=require("node:assert/strict");
const templates={"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]};
function det(input) {
  const M=input.map(r=>r.slice());let d=1n, s=1n;
  for(let i=0;i<M.length-1;i++){
    const j=M.findIndex((r,k)=>k>=i&&r[i]!==0n); if(j<0)return 0n;
    if(j!==i){[M[i],M[j]]=[M[j],M[i]];s=-s;}
    const pivot=M[i][i];
    for(let j=i+1;j<M.length;j++)for(let k=i+1;k<M.length;k++){
      const x=M[j][k]*pivot-M[j][i]*M[i][k];assert.equal(x%d,0n);M[j][k]=x/d;
    }
    d=pivot;
  }
  return s*M.at(-1).at(-1);
}
function factors(n) {
  n=n<0n?-n:n; assert(n>0n); const out=[];
  for(let p=2n;p*p<=n;p++)if(n%p===0n){out.push(Number(p));while(n%p===0n)n/=p;}
  if(n>1n){assert(n<=BigInt(Number.MAX_SAFE_INTEGER));out.push(Number(n));}
  return out;
}
function chart(w,c,finite) {
  const q=w.q; assert.equal(q,11); assert([32,64,128].includes(w.W.length)); assert(Number.isInteger(w.t)&&w.t>=0&&w.t<q); assert(typeof w.swap==='boolean');
  const z=()=>Array(q-1).fill(0n), one=z();one[0]=1n;
  const mod=a=>(a%q+q)%q;
  function rot(a,i){const b=Array(q).fill(0n);for(let j=0;j<a.length;j++)b[mod(i+j)]=a[j];return b.slice(0,-1).map(x=>x-b[q-1]);}
  function mul([a,i],[b,j]){const c=rot(b,i);return [a.map((x,k)=>x+c[k]),mod(i+j)];}
  function inv([a,i]){return [rot(a.map(x=>-x),-i),mod(-i)];}
  const gain=[[z(),0],[z(),1],[one,w.t]];
  if(w.swap)[gain[1],gain[2]]=[gain[2],gain[1]];
  const E=templates[w.name], D=w.W.length; assert.ok(D>=4&&(D&(D-1))===0);
  function walk(u,V) {
    let s=u;const L=[s];for(const b of V){
      const a=s[0], from=E.find(([x,y])=>a===x&&b===y), to=E.find(([x,y])=>a===y&&b===x);
      assert.ok(!!from!==!!to); s=[b,mul(s[1],from?gain[from[2]]:inv(gain[to[2]]))];L.push(s);
    } return L;
  }
  const C=walk([w.W[0],[z(),0]],[...w.W.slice(1),w.W[0]]);
  assert.deepEqual(C.pop(),C[0]); assert.equal(c.bridge.length,D+1);
  assert.equal(c.bridge[0],w.W[c.start]);assert.equal(c.bridge[D],w.W[c.end]);
  const P=walk(C[c.start],c.bridge.slice(1)), h=mul(P[D][1],inv(C[c.end][1]));
  const Y=C.map(([site,phase])=>[site,mul(h,phase)]);assert.deepEqual(P[D],Y[c.end]);
  const list=[...C,...P.slice(1,-1),...Y];assert.equal(list.length,3*D-1);
  const bad=new Set();let checks=0;
  const [p,rho]=finite??[];
  for(let i=0;i<list.length;i++)for(let j=0;j<i;j++){
    const [u,[a,k]]=list[i], [v,[b,l]]=list[j];if(u!==v||k!==l)continue;
    const delta=a.map((x,i)=>x-b[i]), T=delta.map((_,j)=>rot(delta,j));
    checks++;
    if(finite){if(Array.isArray(rho)){assert.equal(p,3);const a=delta.slice();for(let i=a.length-1;i>=rho.length;i--){const c=a[i];for(let j=0;j<rho.length;j++)a[i-rho.length+j]-=c*BigInt(rho[j]);a[i]=0n;}assert(a.some(x=>x%3n!==0n));}else{const n=delta.reduceRight((y,x)=>y*BigInt(rho)+x,0n);assert.notEqual(n%BigInt(p),0n);}continue;}
    const n=det(T);assert.notEqual(n,0n);
    for(const p of factors(n))if(p!==2&&p!==q)bad.add(p);
  }
  
  return {bad,checks,phases:list.length};
}
const polys=[[2,2,1,2,0],[2,0,1,2,1]];
const product=Array(11).fill(0);for(let i=0;i<=5;i++)for(let j=0;j<=5;j++)product[i+j]+=((polys[0][i]??1)*(polys[1][j]??1));
assert(product.every(x=>x%3===1));
const rows=process.argv.slice(2).flatMap(path=>JSON.parse(fs.readFileSync(path,"utf8")));
function checkZeroRaw(w){const m=new Map();for(const [a,b,k] of templates[w.name]){m.set(a+":"+b,k);m.set(b+":"+a,-k);}const sums=[0,0];for(let i=0;i<w.W.length;i++){const k=m.get(w.W[i]+":"+w.W[(i+1)%w.W.length]);if(k)sums[Math.abs(k)-1]+=Math.sign(k);}assert.deepEqual(sums,[0,0]);}
const keys=new Set();let total=0,norms=0,phases=0,finiteChecks=0;
for(const r of rows){
  const {word:w,answer:charts,remain}=r, key=[w.name,w.t,w.swap].join(":");
  if(w.name==='tetra'){checkZeroRaw(w);for(const {W} of r.finite)if(W)checkZeroRaw({...w,W});}
  assert.ok(!keys.has(key));keys.add(key);assert.ok(Array.isArray(charts));
  let intersection=null;
  for(const c of charts){
    const {bad,checks,phases:p}=chart(w,c);total++;norms+=checks;phases+=p;
    intersection=intersection===null?bad:new Set([...intersection].filter(n=>bad.has(n)));
  }
  assert(charts.length>0);assert.deepEqual([...intersection].sort((a,b)=>a-b),remain);
  const expected=[];
  for(const p of remain){
    assert([3,23,67,89,199,331,397,661,683,991,2113,2927,3851].includes(p));
    if(p===3){assert.equal(3**5%11,1);assert.notEqual(3%11,1);expected.push(...polys.map(r=>[3,r]));}
    else{let count=0;for(let rho=2;rho<p;rho++)if(BigInt(rho)**11n%BigInt(p)===1n){expected.push([p,rho]);count++;}assert.equal(count,10);}
  }
  assert.deepEqual(r.finite.map(({p,rho})=>[p,rho]),expected);
  for(const {p,rho,c,W} of r.finite){assert(c);const f=chart(W?{...w,W}:w,c,[p,rho]);finiteChecks++;phases+=f.phases;}

}
for(const name of Object.keys(templates))for(let t=0;t<11;t++)for(const swap of [false,true])assert.ok(keys.has([name,t,swap].join(":")));
console.log(JSON.stringify({rows:rows.length,integralCharts:total,finiteChecks,norms,phases}));
