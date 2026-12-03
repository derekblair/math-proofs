"use strict";
const fs=require("node:fs"), assert=require("node:assert/strict");
const templates={"tetra":[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],"ladder":[[0,1,0],[1,2,0],[0,3,0],[1,4,0],[2,5,0],[3,4,1],[4,5,2]],"barbell1":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,4,0]],"barbell2":[[0,1,0],[1,2,0],[2,3,0],[0,3,1],[4,5,0],[5,6,0],[6,7,0],[4,7,2],[0,8,0],[4,8,0]]};
function det(M) {
  if(M.length===0)return 1n;
  return M[0].reduce((s,v,j)=>s+(j%2?-v:v)*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
}
function factors(n) {
  n=n<0n?-n:n; assert(n>0n); const out=[];
  for(let p=2n;p*p<=n;p++)if(n%p===0n){out.push(Number(p));while(n%p===0n)n/=p;}
  if(n>1n){assert(n<=BigInt(Number.MAX_SAFE_INTEGER));out.push(Number(n));}
  return out;
}
function chart(w,c,finite) {
  const q=w.q; assert.equal(q,5); assert(w.W.length===32||w.W.length===64); assert(Number.isInteger(w.t)&&w.t>=0&&w.t<q); assert(typeof w.swap==='boolean');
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
    if(finite){const n=delta.reduceRight((y,x)=>y*BigInt(rho)+x,0n);assert.notEqual(n%BigInt(p),0n);continue;}
    const n=det(T);assert.notEqual(n,0n);
    for(const p of factors(n))if(p!==2&&p!==q)bad.add(p);
  }
  
  return {bad,checks,phases:list.length};
}
const rows=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const keys=new Set();let total=0,norms=0,phases=0,finiteChecks=0;
for(const r of rows){
  const {word:w,answer:charts,remain}=r, key=[w.name,w.t,w.swap].join(":");
  assert.ok(!keys.has(key));keys.add(key);assert.ok(Array.isArray(charts));
  let intersection=null;
  for(const c of charts){
    const {bad,checks,phases:p}=chart(w,c);total++;norms+=checks;phases+=p;
    intersection=intersection===null?bad:new Set([...intersection].filter(n=>bad.has(n)));
  }
  assert(charts.length>0);assert.deepEqual([...intersection].sort((a,b)=>a-b),remain);
  const expected=[];
  for(const p of remain){
    assert(p===11||p===31);
    for(let rho=2;rho<p;rho++)if(BigInt(rho)**5n%BigInt(p)===1n)expected.push([p,rho]);
  }
  assert.deepEqual(r.finite.map(({p,rho})=>[p,rho]),expected);
  for(const {p,rho,c} of r.finite){assert(c);const f=chart(w,c,[p,rho]);finiteChecks++;phases+=f.phases;}

}
for(const name of Object.keys(templates))for(let t=0;t<5;t++)for(const swap of [false,true])assert.ok(keys.has([name,t,swap].join(":")));
console.log(JSON.stringify({rows:rows.length,integralCharts:total,finiteChecks,norms,phases}));
