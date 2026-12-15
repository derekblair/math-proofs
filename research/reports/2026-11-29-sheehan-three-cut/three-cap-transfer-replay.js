
const N=12, Blue=[[6,8,4],[0,10,2],[3,9,5,1,7,11]], Bcuts=[[8,4],[10,2],[3,9]], terms=Bcuts.flat();
const ring=C=>C.map((v,i)=>[v,C[(i+1)%C.length]]);
const red=ring([...Array(N).keys()]),blue=Blue.flatMap(ring);
const ky=(a,b)=>Math.min(a,b)*N+Math.max(a,b), cut=new Set(Bcuts.map(([u,v])=>ky(u,v)));
const K=red.concat(blue).filter(([u,v])=>!cut.has(ky(u,v)));
const adj=Array.from({length:N},()=>[]);for(const [u,v]of K){adj[u].push(v);adj[v].push(u);}
function match(xs){if(!xs.length)return [[]];return xs.slice(1).flatMap(v=>match(xs.slice(1).filter(w=>w!==v)).map(q=>[[xs[0],v],...q]));}
const matchKey=T=>T.map(([u,v])=>[Math.min(u,v),Math.max(u,v)]).sort((a,b)=>a[0]-b[0]).map(e=>e.join(",")).join(";");
let allMatch=match([0,1,2,3,4,5]), full=0;const actual=new Map();
function complements(p,ending){
 const used=new Set(p.slice(1).map((w,j)=>ky(w,p[j])));
 if(ending)used.add(ky(p[0],p.at(-1)));
 let tips=terms.filter(v=>ending||v!==p[0]&&v!==p.at(-1)), mark=new Set(), T=[];
 for(const x of tips)if(!mark.has(x)){
   let u=x,v=-1;mark.add(u);
   for(;;){let h=adj[u].find(w=>w!==v&&!used.has(ky(u,w)));if(h===undefined)break;v=u;u=h;mark.add(u);}
   if(u===x||!tips.includes(u))throw Error("ports");
   T.push([terms.indexOf(x),terms.indexOf(u)]);
 }
 if(mark.size!==N)return null;
 return T;
}
const B0=[[0,1],[2,3],[4,5]];
function conn(A,B){let q=[0],s=new Set(q);for(let i=0;i<q.length;i++)for(let [u,v]of A.concat(B)){
  let w=u===q[i]?v:v===q[i]?u:-1;if(w>=0&&!s.has(w)){q.push(w);s.add(w);}
 }return q.length===6;}
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
 const remaining=[0,1,2,3,4,5].filter(u=>u!==i&&u!==j), kinds=match(remaining), counts=[0,0,0];
 function go(p,U){let v=p.at(-1);if(v===terms[j]){if(p.length===N){const f=complements(p,false);if(f){const k=kinds.findIndex(d=>matchKey(d)===matchKey(f));counts[k]++;}}return;}
    for(const w of adj[v])if(!(U>>w&1))go(p.concat(w),U|1<<w);
 }
 go([terms[i]],1<<terms[i]);
 actual.set(i+","+j,{kinds,counts,par:counts.map(x=>x%2)});
}
let vec=0;function dfs(p,U){
 const v=p.at(-1);
 if(p.length===N){
  if(p[1]<v&&adj[v].includes(0)){
   const T=complements(p,true);
   if(T){full++;for(const [i,A]of allMatch.entries())if(conn(A,T))vec^=1<<i;}
  }
  return;
 }
 for(const w of adj[v])if(!(U>>w&1))dfs(p.concat(w),U|1<<w);
}
dfs([0],1);
let base=0,errs=0;
for(let [i,A]of allMatch.entries()){
 if(conn(A,B0))base|=1<<i;
 for(const f of A){
   const {kinds,par}=actual.get(f.join(","));
   const r=A.filter(e=>e!==f);
   let h=0;for(let j=0;j<3;j++)if(matchKey(kinds[j])!==matchKey(r))h^=par[j];
   if(h!==(vec>>i&1))errs++;
 }
}

function literalCaps() {
 const n=12,R=[...Array(n).keys()].map(i=>[i,(i+1)%n]),F=[[6,8,4],[0,10,2],[3,9,5,1,7,11]]
  .flatMap(C=>C.map((v,i)=>[v,C[(i+1)%C.length]])), D=[[8,4],[10,2],[3,9]];
 const T=D.flat(), key=(a,b)=>Math.min(a,b)*n+Math.max(a,b),
  no=new Set(D.map(([u,v])=>key(u,v))),K=R.concat(F).filter(([u,v])=>!no.has(key(u,v)));
 function pair(xs){if(!xs.length)return [[]];return xs.slice(1).flatMap(v=>pair(xs.slice(1).filter(w=>v!==w)).map(q=>[[xs[0],v],...q]));}
 const A0=pair([0,1,2,3,4,5]), rows=[];
 for(const A1 of A0){
  const A=A1.map(([u,v])=>[T[u],T[v]]),E=K.concat(A),nb=Array.from({length:n},()=>[]);
  E.forEach(([u,v],i)=>{nb[u].push([v,i]);nb[v].push([u,i]);});
  // Every unordered decomposition has a unique cycle with the labelled red edge 0->1.
  const used=new Set([0]),cnt=[0,0,0,0],mom=Array(E.length).fill(0);
  function compConn(){
   let q=[0],vis=1;
   for(let i=0;i<q.length;i++)for(const [u,id]of nb[q[i]])if(!used.has(id)&&!(vis>>u&1)){q.push(u);vis|=1<<u;}
   return q.length===n;
  }
  function dfs(v,S){
   if(S===(1<<n)-1){
    for(const [w,id]of nb[v])if(w===0){
      used.add(id);
      if(compConn()){
       const flags=[0,1,2].map(i=>+used.has(K.length+i)),num=flags.reduce((x,y)=>x+y), redCanonical=num<=1;
       const idx=num===1?1+flags.indexOf(1):num===2?1+flags.indexOf(0):0;cnt[idx]++;
       for(let j=0;j<E.length;j++)mom[j]^=+(used.has(j)===redCanonical);
      }
      used.delete(id);
    }
    return;
   }
   for(const [w,id]of nb[v])if(!(S>>w&1)){used.add(id);dfs(w,S|1<<w);used.delete(id);}
  }
  dfs(1,3);
  if(!mom.every(x=>x===mom[0]))throw Error("pair-edge parity failed");
  rows.push({A:A1,cnt,momParity:mom[0]});
 }
 return rows;
}

function scalarRank() {
 const all=[0,1,2,3,4,5],edges=[];
 for(let u=0;u<6;u++)for(let v=u+1;v<6;v++)if((u>>1)!==(v>>1))edges.push([u,v]);
 let vars=edges.flatMap(f=>match(all.filter(x=>!f.includes(x))).map(T=>({f,T})));
 let rows=[],right=[];
 for(const A of allMatch)for(const f of A)if((f[0]>>1)!==(f[1]>>1)){
  let rest=A.filter(g=>g!==f), mask=0n;
  for(let j=0;j<vars.length;j++){let z=vars[j];if(z.f.join(",")===f.join(",")&&matchKey(z.T)!==matchKey(rest))mask|=1n<<BigInt(j);}
  rows.push(mask);right.push(BigInt(+conn(A,B0)));
 }
 function rank(rs){let a=rs.slice(),p=0;
  for(let j=0;j<=vars.length;j++){const m=1n<<BigInt(j);let k=a.findIndex((r,i)=>i>=p&&(r&m)!==0n);if(k<0)continue;
   [a[p],a[k]]=[a[k],a[p]];for(let i=p+1;i<a.length;i++)if(a[i]&m)a[i]^=a[p];p++;}
  return p;
 }
 let matrixRank=rank(rows),augRank=rank(rows.map((r,i)=>r|(right[i]<<BigInt(vars.length))));
 return {vars:vars.length,equations:rows.length,matrixRank,augRank,nullity:vars.length-matrixRank};
}

const literal=literalCaps(), system=scalarRank();
for(const [i,row]of literal.entries())for(const c of row.cnt)if(c%2!==(base>>i&1))throw Error("independent literal disagreement");
const ordinary=Array.from(actual.entries()).filter(([f])=>f==="0,1"||f==="2,3"||f==="4,5");
if(vec!==base||base!==14256||errs||full!==21||ordinary.some(([_,d])=>d.par.some(Boolean))||
  system.matrixRank!==24||system.augRank!==24||system.nullity!==12)throw Error("parity trace mismatch");
console.log(JSON.stringify({K,cut:Bcuts,full,base,literal,system,transfer:[...actual]}));
