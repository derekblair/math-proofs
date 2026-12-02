'use strict';
const A=require('node:assert/strict');
const subsets=(n,k)=>{const a=[];const g=(i,m,c)=>{if(!c){a.push(m);return}for(let j=i;j<=n-c;j++)g(j+1,m|(1<<j),c-1)};g(0,0,k);return a};
const bit=v=>1<<v, unit=()=>new Set([0]), flip=(s,x)=>s.has(x)?s.delete(x):s.add(x), bits=(u,n)=>Array.from({length:n},(_,i)=>i).filter(i=>bit(i)&u);
const add=(a,b)=>{for(const v of b)flip(a,v)};
function times(p, mask){const z=new Set;for(const m of p)for(let r=mask;r;r&=r-1){const b=r&-r;if(!(b&m))flip(z,b|m)}return z}
function forest(n,L){const p=Array.from({length:n},(_,i)=>i), find=v=>p[v]===v?v:p[v]=find(p[v]);for(const [u,v] of L){const a=find(u),b=find(v);if(a===b)return null;p[a]=b}const q={};for(let i=0;i<n;i++){const j=find(i);q[j]=(q[j]??0)|bit(i)}return Object.values(q)}
function poly(parts,s){return parts.filter(c=>!(c&bit(s))).reduce(times,unit())}
function tree(n,L){return L.length===n-1&&!!forest(n,L)}
function walks(n,E,start,roster,cb){const adj=Array.from({length:n},()=>[]);E.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i])});const go=(u,seen,mask)=>{if(seen===roster){cb(u,mask);return}for(const [v,i] of adj[u]){if(!(seen&bit(v))&&(roster&bit(v)))go(v,seen|bit(v),mask|bit(i))}};go(start,bit(start),0)}
const rim=n=>Array.from({length:n},(_,i)=>[i,(i+1)%n]);
const key=([u,v])=>Math.min(u,v)*32+Math.max(u,v);
let state=340211;const rnd=n=>((state=(Math.imul(1664525,state)+1013904223)>>>0)>>>9)%n;
const perm=n=>{const a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a};
const cycle=p=>p.map((v,i)=>[v,p[(i+1)%p.length]]);
let fixtures=0, stars=0, general=0, minimal=0, unpacked=0, goodTerms=0,badTerms=0;
function check(n,H,F,D,s,r,w,needDiff=false){
  const q=D.length,cut=new Set([key([s,r]),...D.map(key)]),C=H.concat(F).filter(e=>!cut.has(key(e)));
  const all=(1<<n)-1,B=F.filter(e=>!cut.has(key(e))), plant=poly(forest(n,B),s);
  const G=new Set,V=new Set,goods=[],bads=[];
  walks(n,C,s,all,(t,mask)=>{
    if(t!==r&&t!==w)return;
    const E=C.filter((_,i)=>!(bit(i)&mask)),P=forest(n,E);
    if(P){add(G,poly(P,s));goodTerms++;goods.push(E)}
  });
  for(const t of [r,w])walks(n,C,t,all^bit(s),(z,mask)=>{
    const E=C.filter((_,i)=>!(bit(i)&mask)),P=forest(n,E);
    if(P){add(V,times(poly(P,s),bit(z)));badTerms++;bads.push([z,E])}
  });
  A.deepEqual([...G].sort(),[...V].sort());
  if(needDiff){const a=new Set(G);add(a,plant);A(a.size>0);minimal++;}
  function test(T,W){let g=0,b=0;for(const E of goods)g^=+tree(n,E.concat(T));
    for(const [z,E] of bads)for(let j=0;j<T.length;j++)if(T[j].includes(z))b^=+tree(n,E.concat(T.filter((_,i)=>i!==j)));
    let v=0;for(const x of W)if(V.has(x))v^=1;A.equal(g,b);A.equal(v,b);
  }
  for(const m of subsets(n,q-1).filter(k=>!(k&bit(s)))){test(bits(m,n).map(v=>[s,v]),new Set([m]));stars++}
  for(let k=0;k<12;k++){
    const T=Array.from({length:q-1},()=>{const a=rnd(n),i=rnd(n-1);return [a,i+(i>=a)]});
    const W=T.reduce((acc,[x,y])=>times(acc,(x===s?0:bit(x))|(y===s?0:bit(y))),unit());
    test(T,W);general++;
  }
  fixtures++;
}
for(let n=5;n<=10;n++)for(let it=0;it<15;it++){
  const H=rim(n),K=new Set(H.map(key));let F,Acycles;
  for(let j=0;j<10000;j++){
    const p=perm(n),a=n>=6&&it%3===0?3:n;
    Acycles=a===n?[cycle(p)]:[cycle(p.slice(0,a)),cycle(p.slice(a))];
    F=Acycles.flat();if(F.every(e=>!K.has(key(e))))break;if(j===9999)throw Error('generator');
  }
  for(let m=0;m<3;m++){
    const D=Acycles.flatMap(c=>{const d=c.filter(()=>rnd(5)<=m+1);return d.length?d:[c[rnd(c.length)]]});
    const [s,w]=D[rnd(D.length)],r=(s+(rnd(2)?1:n-1))%n;
    check(n,H,F,D,s,r,w);
  }
  const hf=H.concat(F),all=(1<<n)-1;let support=Infinity,base=0;
  walks(n,hf,0,all,(v,p)=>{
    const i=hf.findIndex(e=>key(e)===key([0,v]));if(i<0)return;
    const M=p|bit(i),B=M>>>n;if(!B)return;if(bits(B,n).length<support){support=bits(B,n).length;base=M}
  });
  A(base!==0);
  const BD=F.filter((_,j)=>bit(n+j)&base),[s,w]=BD[0],r=H.find((e,i)=>e.includes(s)&&!(bit(i)&base)).find(v=>v!==s);
  check(n,H,F,F.filter(e=>!BD.includes(e)).concat([[s,w]]),s,r,w,true);
}
let spans=0,rows=0;
for(let n=2;n<=6;n++){
  const L=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)L.push([i,j]);
  const partitions=(v,P)=>{if(v<n){for(let j=0;j<=P.length;j++)partitions(v+1,P.map((a,i)=>i===j?a|bit(v):a).concat(j===P.length?[bit(v)]:[]));return}
    const q=P.length,M=subsets(n-1,q-1).map(x=>x<<1),idx=new Map(M.map((x,i)=>[x,i])),rank=new Map;
    const labels=Array.from({length:n},(_,v)=>P.findIndex(c=>c&bit(v)));
    for(const sm of subsets(L.length,q-1)){const T=bits(sm,L.length).map(i=>L[i]);
      if(!tree(q,T.map(([u,v])=>[labels[u],labels[v]])))continue;rows++;
      const W=T.reduce((acc,[u,v])=>times(acc,(u?bit(u):0)|(v?bit(v):0)),unit());
      let a=0;for(const x of W)a|=bit(idx.get(x));for(let i=0;i<M.length;i++)if(a&bit(i)){if(!rank.has(i)){rank.set(i,a);break}a^=rank.get(i)}
    }
    A.equal(rank.size,M.length);spans++;
  };partitions(0,[]);
}
console.log({fixtures, stars, general, minimal, goodTerms,badTerms, spans,rows});
