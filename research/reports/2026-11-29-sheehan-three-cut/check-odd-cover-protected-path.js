'use strict';
let seed=1723601,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const ids=n=>Array.from({length:n},(_,i)=>i),ek=(u,v)=>Math.min(u,v)+':'+Math.max(u,v);
const adj=(n,E)=>{const a=ids(n).map(()=>[]);for(const [u,v] of E){a[u].push(v);a[v].push(u)}return a;};
const red=n=>ids(n).map(i=>[i,(i+1)%n]);
function shuffle(a){for(let i=a.length-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]];}return a}
function sample(s){
 const n=s.reduce((a,b)=>a+b,0),R=red(n).map(e=>ek(...e)),q=ids(n);
 for(let t=0;t<30000;t++){
  shuffle(q);let B=[];
  for(let k=0,j=0;k<s.length;j+=s[k++])for(let i=0;i<s[k];i++)B.push([q[j+i],q[j+(i+1)%s[k]]]);
  if(B.every(e=>!R.includes(ek(...e))))return B;
 }
 throw Error('generation');
}
function cert(n,B,P,pick){
 const C=adj(n,B),inside=new Set(P.slice(1,-1)),end=new Set([P[0],P.at(-1)]);
 const out=new Set(ids(n).filter(i=>!P.includes(i))),used=new Set(),bad=[],choice=[],tree=[];
 for(let i=0;i<n;i++)if(!inside.has(i)&&!used.has(i)){
   const D=[i],par=new Map([[i,-1]]);
   for(let m=0;m<D.length;m++)for(const j of C[D[m]])if(!inside.has(j)&&!par.has(j)){D.push(j);par.set(j,D[m]);}
   D.forEach(x=>used.add(x));const S=D.filter(x=>!end.has(x)),q=D.find(x=>end.has(x));
   const want=new Set(S);
   if(S.length%2){
     if(q!==undefined)want.add(q);
     else {const j=S[pick?pick(S):0];bad.push(j);choice.push(S);want.delete(j);}
   }
   for(let m=D.length-1;m>0;m--){const v=D[m],w=par.get(v);
     if(want.has(v)){tree.push([w,v]);if(want.has(w))want.delete(w);else want.add(w);}
   }
   if(want.has(D[0]))throw Error('odd root');
 }
 return {bad,choice,tree,out};
}
function literal(n,R,B,P,bad){
 const goal=ids(n).reduce((m,i)=>bad.includes(i)?m:m|1<<i,0),Q=adj(n,R.concat(B));
 const W=new Set(R.map(e=>ek(...e))), v=P[0],x=P.at(-1),S=P.reduce((s,i)=>s|1<<i,0);
 let count=0,alt=0;
 function rec(i,M,blue,len){
   if((M&goal)===goal&&len>=3&&Q[i].includes(v)){
     count++;if(blue||!W.has(ek(i,v))||len<n)alt++;
   }
   for(const j of Q[i])if(!(M>>j&1))rec(j,M|1<<j,blue||!W.has(ek(i,j)),len+1);
 }
 rec(x,S,false,P.length);return [count,alt];
}
let fixtures=0,certs=0,protectedFull=0,nearOnly=0,noZero=null,testedNoZero=0, varied=0;
const samples=[[3,3],[3,4],[3,5],[3,3,3],[3,3,4],[5,5],[3,3,5],[3,3,3,3],[3,4,5],[3,3,3,4]];
for(let t=0;t<230;t++){
 const sizes=samples[t%samples.length],n=sizes.reduce((a,b)=>a+b,0),B=sample(sizes),R=red(n);
 fixtures++;
 let zero=false;
 for(let i=0;i<n;i++)for(let len=2;len<n;len++){
  const P=ids(len).map(j=>(i+j)%n),a=cert(n,B,P,null),b=cert(n,B,P,x=>rand(x.length));
  if(a.bad.length!==b.bad.length)throw Error('bad parity allocation');
  if(!a.bad.length)zero=true;
  for(const z of [a,b]){
    if(z.out.size===z.bad.length)continue;
    const X=adj(n,z.tree);
    if([...z.out].some(v=>(X[v].length%2)!==Number(!z.bad.includes(v))))throw Error('prescribed parity');
    const [c,d]=literal(n,R,z.tree,P,z.bad);
    if(c%2||d<1)throw Error(JSON.stringify({n,B,P,c,d,bad:z.bad}));
    certs++;if(!z.bad.length)protectedFull++;else nearOnly++;
  }
  if(a.bad.some((x,i)=>b.bad[i]!==x))varied++;
 }
 if(!zero&&!noZero)noZero={n,B,sizes};
}
for(let t=0;t<450&&!noZero;t++){
 const sizes=ids(5+rand(4)).map(()=>3+2*rand(2)),n=sizes.reduce((a,b)=>a+b,0),B=sample(sizes);
 testedNoZero++;
 let zero=false;
 for(let i=0;i<n&&!zero;i++)for(let len=2;len<n&&!zero;len++){
   const z=cert(n,B,ids(len).map(j=>(i+j)%n));
   zero=!z.bad.length;
 }
 if(!zero)noZero={n,B,sizes};
}
console.log({fixtures,certs,protectedFull,nearOnly,varied,noZero,testedNoZero});

if(noZero){
 const {n,B}=noZero, a=adj(n,B.concat(red(n))), use=new Set(B.map(x=>ek(...x)));
 let visits=0;
 function walk(P,M,hasBlue){
   if(++visits>2000000)throw Error('alternate search budget');
   if(P.length===n){const w=P.at(-1);return a[w].includes(0)&&(hasBlue||use.has(ek(w,0)))?P:null;}
   const x=P.at(-1), opts=a[x].filter(y=>!(M>>y&1)).sort((u,v)=>
    a[u].filter(z=>!(M>>z&1)).length-a[v].filter(z=>!(M>>z&1)).length||
      Number(use.has(ek(x,v)))-Number(use.has(ek(x,u))));
   for(const y of opts){const q=walk(P.concat(y),M|1<<y,hasBlue||use.has(ek(x,y)));if(q)return q;}
   return null;
 }
 const W=walk([0],1,false);
 if(!W||W.length!==n||new Set(W).size!==n||W.some((u,i)=>!a[u].includes(W[(i+1)%n])))throw Error('alternate literal');
 console.log(JSON.stringify({fixtureAlternate:W,visits,examinedIntervals:n*(n-2)}));
}
