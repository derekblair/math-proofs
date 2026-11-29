"use strict";
function census(max=8,disjoint=true){
const M=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]],P=[...M.flat()];
let store=[new Map(),new Map()],rows=[];
const perm=(A,f,L=[])=>{if(!A.length)f(L);else for(const x of A)perm(A.filter(y=>x!==y),f,[...L,x]);};
for(let n=4;n<=max;n++){
 const V=Array.from({length:n},(_,i)=>i),r=[], e=(x,y)=>n*Math.min(x,y)+Math.max(x,y), E=(L)=>L.slice(1).map((x,i)=>e(x,L[i]));
 let total=0;const cnt=[0,0];
 for(let i=1;i<n-1;i++)for(let j=1;j<n-1;j++){if(i===j)continue;let w=4;r[0]=0;r[n-1]=1;for(let z=1;z<n-1;z++)r[z]=z===i?2:z===j?3:w++;let R=E(r),Rs=new Set(R),C=R.map((e,i)=>[e,i]);
 perm(V.filter(x=>x!==2&&x!==3),A=>{let q=[2,...A,3],b=E(q);if(b.some(d=>Rs.has(d)))return;
  total++;let adj=V.map(()=>[]), red=new Map(R.map((d,i)=>[d,1<<i]));for(const g of [...R,...b]){let u=g/n|0,v=g%n;adj[u].push(v);adj[v].push(u);}
  let cand=[];for(const [x,i] of C) {cand.push([1<<i,[x],0]);for(let j=i+1+(disjoint?1:0);j<R.length;j++)cand.push([(1<<i)|(1<<j),[x,R[j]],1]);}
  const path=(a,t,allow,fn)=>{function dfs(u,bits,mark){if(!bits){if(adj[u].includes(t))fn(mark|(red.get(e(u,t))||0));return;}for(const v of adj[u])if(bits>>v&1)dfs(v,bits^(1<<v),mark|(red.get(e(u,v))||0));}dfs(a,allow,0);};
  const all=(1<<n)-1;
  let ps=Array(6).fill(null).map(()=>[]);
  for(let i=0;i<6;i++){let [a,b]=P[i];path(a,b,all^(1<<a)^(1<<b),l=>ps[i].push(l));}
  cand=cand.filter(([m])=>ps[0].reduce((z,v)=>z+((v&m)===m),0)===1);if(!cand.length)return;
  let cv=Array(3).fill(null).map(()=>new Set());
  for(let i=0;i<3;i++){const [[a,b],[c,d]]=M[i],I=all&~15;
   for(let u=I;;u=(u-1)&I){path(a,b,u,x=>path(c,d,I^u,y=>cv[i].add(x|y)));if(!u)break;}
  }
  for(const [m,marks,t] of cand){const p=ps.reduce((s,A,i)=>s|(+A.some(x=>(x&m)===m)<<i),0),c=cv.reduce((s,A,i)=>s|(+[...A].some(x=>(x&m)===m)<<i),0), key=p+64*c;cnt[t]++;
  if(!store[t].has(key))store[t].set(key,{n,r,q,marks:marks.map(x=>[x/n|0,x%n]),p,c});
  }
 });
 }
 rows.push({n,total,cnt,sig:store.map(x=>x.size)});
}
const bad=[];for(const x of store[0].values())for(const y of store[1].values())if((x.p&y.p)===1&&!(Array.from({length:3},(_,i)=>i).some(i=>(x.c>>i&1)&&(y.c&~(1<<i)))))bad.push({x,y});
bad.sort((a,b)=>a.x.n+a.y.n-b.x.n-b.y.n);
return{rows,bad:bad.slice(0,5),num:bad.length,signatures:store.map(x=>[...x.values()])};}
const z=census(10),expected=[[2,4,2],[6,8,14],[46,36,118],[354,104,844],[3106,324,4990],[29926,796,29248],[315862,2104,153248]];
if(z.num||JSON.stringify(z.rows.map(o=>[o.total,...o.cnt]))!==JSON.stringify(expected)||z.signatures[0].length!==16||z.signatures[1].length!==100)throw Error('full positional census mismatch');
console.log(JSON.stringify({rows:z.rows,bad:z.bad,num:z.num,signatures:z.signatures.map(a=>a.length)},null,2));
