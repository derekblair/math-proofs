const assert=require("node:assert/strict"),N=5,V=[0,1,2,3,4],fac=[1,1,2,6,24,120,720,5040,40320,362880,3628800],P15=[1,15,225,3375,50625],NT=15**5;
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(p=>[x,...p])):[[]],PS=perm(V);
const pp=[];function gen(p,k){if(p.length===4){pp.push(p);return;}for(let i=0;i<=k;i++)gen([...p,i],Math.max(k,i+1));}gen([],0);assert.equal(pp.length,15);
const ppID=new Map(pp.map((p,i)=>[p.join(),i])),other=V.map(i=>V.filter(j=>i!==j));
const normalize=a=>{let m=new Map();return a.map(x=>{if(!m.has(x))m.set(x,m.size);return m.get(x);});};
const act=PS.map(p=>V.map(i=>pp.map(q=>{
 const t=[];for(let x=0;x<4;x++)t[other[p[i]].indexOf(p[other[i][x]])]=q[x];
 return P15[p[i]]*ppID.get(normalize(t).join());})));
const edges=V.flatMap(a=>V.filter(b=>b>a).map(b=>[a,b]));
const enc=JSON.stringify,lex=(a,b)=>a===b?0:a<b?-1:1;
function adj(typ){
 let nv=0,ids=V.map(i=>Array.from({length:1+Math.max(...pp[typ[i]])},()=>nv++));
 let a=Array.from({length:nv},()=>[]);
 for(const [i,j] of edges){let x=ids[i][pp[typ[i]][other[i].indexOf(j)]],y=ids[j][pp[typ[j]][other[j].indexOf(i)]];a[x].push(y);a[y].push(x);}
 return a;
}
function parts(a,exclude=-1){
 let unseen=new Set(a.map((_,i)=>i).filter(i=>i!==exclude)),S=[];
 while(unseen.size){const p=[unseen.values().next().value];unseen.delete(p[0]);
  for(let k=0;k<p.length;k++)for(const x of a[p[k]])if(unseen.has(x)){unseen.delete(x);p.push(x);}
  S.push(p);}
 return S;
}
function one(a,vs){
 const n=vs.length; const di=new Map();for(const i of vs){const d=a[i].length;if(!di.has(d))di.set(d,[]);di.get(d).push(i);}
 function refine(P){
  let loop=true;while(loop){loop=false;const np=[],id=[];
  P.forEach((c,i)=>c.forEach(j=>id[j]=i));
  for(const c of P){
   const S=new Map();for(const x of c){const d=Array(P.length).fill(0);for(const y of a[x])d[id[y]]++;const k=d.join();if(!S.has(k))S.set(k,[]);S.get(k).push(x);}
   if(S.size>1)loop=true;for(const k of [...S.keys()].sort())np.push(S.get(k));
  }P=np;
  }return P;
 }
 let best=null,ways=0;
 function rec(P){P=refine(P);const k=P.findIndex(c=>c.length>1);
  if(k<0){const o=P.flat(),S=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)S.push(+a[o[i]].includes(o[j]));const x=S.join("");
   if(best===null||x<best){best=x;ways=1;}else if(x===best)ways++;
  }else for(const x of P[k])rec(P.slice(0,k).concat([[x],P[k].filter(y=>y!==x)],P.slice(k+1)));
 }
 rec([...di.keys()].sort((a,b)=>a-b).map(k=>di.get(k)));
 return {id:n+":"+best,aut:ways};
}
function key(a){
 const cc=parts(a),cs=cc.map(c=>one(a,c)).sort((a,b)=>lex(a.id,b.id)), ids=cs.map(x=>x.id);
 let au=1,r=0;for(let i=0;i<cs.length;i++){r=i>0&&cs[i].id===cs[i-1].id?r+1:1;au*=r*cs[i].aut;}
 return {id:ids.join("|"),aut:au,connected:cc.length===1,bicon:cc.length===1&&a.length>=3&&a.every((_,x)=>parts(a,x).length===1)};
}
const bucket=new Map(),seen=new Uint8Array(NT);
let marked=0,orbitEntries=0;
for(let q=0;q<NT;q++)if(!seen[q]){
 let t=P15.map(x=>Math.floor(q/x)%15),st=0,sc=0;marked++;
 for(const a of act){const i=V.reduce((z,x)=>z+a[x][t[x]],0);if(!seen[i])sc++;seen[i]=1;if(i===q)st++;}
 assert.equal(sc*st,120);orbitEntries+=sc;
 const G=adj(t),z=key(G), f=t.reduce((z,x)=>z*fac[Math.max(...pp[x])],1);
 let y=bucket.get(z.id);
 if(!y){y={...z,n:G.length,w:0,quotients:0,marked:0,rep:t};bucket.set(z.id,y);}
 assert.equal(z.aut,y.aut);assert.equal(z.aut%st,0);
 y.w+=f*(120/st);y.quotients+=z.aut/st;y.marked++;
}
assert.equal(orbitEntries,NT);
function brute(G){
 const n=G.length, P=[],e=G.flatMap((v,i)=>v.filter(j=>j>i).map(j=>[i,j])), bs=Array(5).fill(0);let count=0,weighted=0;
 function rec(i,q,mask){if(n-i<5-q)return; if(i===n){assert.equal(q,5);assert.equal(mask,1023);count++;weighted+=bs.reduce((a,k)=>a*fac[k-1],1);return;}
  for(let t=0;t<=Math.min(q,4);t++){let M=mask,ok=true;for(const j of G[i])if(j<i){if(P[j]===t){ok=false;break;}
    const a=Math.min(t,P[j]),b=Math.max(t,P[j]),k=edges.findIndex(([i,j])=>i===a&&j===b);if(M&(1<<k)){ok=false;break;} M|=1<<k;}
   if(ok){P[i]=t;bs[t]++;rec(i+1,Math.max(q,t+1),M);bs[t]--;}
  }
 }
 rec(0,0,0);return [count,weighted];
}
const rows=[...bucket.values()].sort((a,b)=>a.n-b.n||lex(a.id,b.id));let audit=0,sum=0,dist={},conn={},bi={};
for(const r of rows){
 const {n,w,aut,connected,bicon}=r;sum+=r.marked;
 dist[n]=(dist[n]||0)+1;
 if(connected)conn[n]=(conn[n]||0)+1;
 if(bicon)bi[n]=(bi[n]||0)+1;
 if(n<=9){const [p,z]=brute(adj(r.rep));assert.equal(p,r.quotients);assert.equal(w*aut,120*z);audit++;}
 r.coefficient=((n-5)%2?-1:1)*w;
 assert(r.coefficient!==0);
}
assert.equal(sum,marked);
assert.equal(Object.values(bi).reduce((a,b)=>a+b),7);
console.log(enc({types:rows.length,connected:Object.values(conn).reduce((a,b)=>a+b),bicon:7,marked,orbitEntries,audit,dist,conn,bi,
 biconRows:rows.filter(r=>r.bicon).map(({n,quotients,coefficient,rep})=>({n,quotients,coefficient,rep}))}));
if(process.argv.includes("--rows"))for(const r of rows)console.log(enc(r));
