import assert from 'node:assert/strict';
const key=(a,b)=>a<b?a+','+b:b+','+a;
let rng=0x3a771e41;
const rnd=m=>((rng=(Math.imul(1664525,rng)+1013904223)>>>0)>>>8)%m;
function perms(a){if(!a.length)return [[]];return a.flatMap((x,j)=>perms(a.filter((_,i)=>i!==j)).map(p=>[x,...p]));}
function edgeSet(w,closed=false){return new Set(w.slice(1).map((x,i)=>key(w[i],x)).concat(closed?[key(w.at(-1),w[0])]:[]));}
function triples(G,P,M,a,b){
 const e=G.concat([[a,b]]), id=e.length-1, adj=Array.from({length:P.length},()=>[]);
 e.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
 let endpoints=0, rotations=0, cycles=0, example=null;
 const stack=[a,b];
 function visit(){
   if(stack.length===P.length){
    const v=stack.at(-1), pred=stack.at(-2);
    let d=0,c=0;
    for(const [u,i] of adj[v]){
     if(u===pred)continue; // only possible parallel edge is distinguished a-b, neither can be final
     if(u===a){c++; cycles++; if(stack.some((x,j)=>x!==[P[0],...P.slice(1).reverse()][j]))example=stack.slice();}
     else {d++; const j=stack.indexOf(u);const w=stack.slice(0,j+1).concat(stack.slice(j+1).reverse());assert.equal(w[0],a);assert.equal(w[1],b);assert(adj[w.at(-1)].some(([t])=>t===u));}
    }
    assert.equal(d+c,2);rotations+=d;endpoints++;
    return;
   }
   for(const [u] of adj[stack.at(-1)])if(!stack.includes(u)){stack.push(u);visit();stack.pop();}
 }
 assert.equal(adj[a].some(([v,i])=>v===b&&i===id),true);
 visit();assert.equal(rotations%2,0);assert.equal(cycles%2,0);assert(cycles>=2);assert(example);
 return {endpoints,rotations,cycles,example};
}
let cells=0,paths=0,rots=0,cycleCount=0,parallel=0,unmatched=0,matched=0;
for(let n=4;n<=11;n++)for(let q=0;q<100;q++){
 const red=Array.from({length:n-1},(_,i)=>[i,i+1]), roster=Array.from({length:n},(_,j)=>j);
 const even=n%2===0;
 const a=q%3===0&&even?roster.slice(1,-1):q%3===1&&!even?roster.slice(1):roster.slice(0,even?n:n-1);
 if(a.length%2)continue;
 for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}
 const M=Array.from({length:a.length/2},(_,j)=>[a[2*j],a[2*j+1]]);
 if(M.some(([i,j])=>Math.abs(i-j)===1))continue;
 if(a.includes(0)&&a.includes(n-1))matched++;else unmatched++;
 if(M.some(([i,j])=>key(i,j)===key(0,n-1)))parallel++;
 const t=triples(red.concat(M),roster,M,0,n-1);
 cells++;paths+=t.endpoints;rots+=t.rotations;cycleCount+=t.cycles;
}
const T=[0,1,4,5], S=[0,1,2,3,4,5,6,7],
 A=new Set(S.slice(0,4)), B=new Set(S.slice(4));
const g=S.flatMap(x=>S.filter(y=>x<y&&A.has(x)!==A.has(y)&&![[0,4],[1,5]].some(([u,v])=>x===u&&y===v)).map(y=>[x,y]));
const E=new Set(g.map(([u,v])=>key(u,v)));
const adj=(u,v)=>E.has(key(u,v));
function sweepPath(s,t,allowed){return perms(allowed.filter(x=>x!==s&&x!==t)).map(p=>[s,...p,t]).filter(p=>p.every((x,i)=>!i||adj(p[i-1],x)));}
function match(E,V){if(!V.length)return [];let a=V[0];for(const b of V.slice(1))if(E.has(key(a,b))){const r=match(E,V.filter(x=>x!==a&&x!==b));if(r)return [[a,b],...r];}return null;}
let four=0,alternateCount=0,first=null;
for(let mask=0;mask<16;mask++)for(const P of sweepPath(0,4,[0,4,...[2,3,6,7].filter((_,i)=>mask>>i&1)])){
 const X=S.filter(x=>!P.includes(x));
 if(!X.includes(1)||!X.includes(5))continue;
 for(const Q of sweepPath(1,5,X)){
  const p=new Set([...edgeSet(P),...edgeSet(Q)]), blue=new Set([...E].filter(k=>!p.has(k)));
  const M=match(blue,S);assert(M);
  const W=[...P,...Q.slice().reverse()]; // paired exterior caps (0,1) and (4,5)
  const H=new Set([...p,...M.map(([u,v])=>key(u,v)),key(0,1),key(4,5)]);
  const all=perms(S.slice(2)).map(w=>[0,1,...w]).filter(w=>{const ee=edgeSet(w,true);return [...ee].every(k=>H.has(k));});
  assert(all.length>=2&&all.length%2===0);
  assert(all.every(w=>edgeSet(w,true).has(key(4,5))));
  four++;alternateCount+=all.length;
  if(!first){const p0=edgeSet(W,true);const alt=all.find(w=>[...edgeSet(w,true)].some(e=>!p0.has(e)));assert(alt);first={P,Q,M,alt};}
 }
}
console.log(JSON.stringify({cells,paths,rots,cycleCount,parallel,unmatched,matched,four,alternateCount,first}));

function possible(n,blue,S){
 const E=blue.filter(([u,v])=>S.includes(u)&&S.includes(v));
 const allowed=new Set([S[0],S.at(-1)]);
 function f(U){
  if(!U.length)return [];
  const a=U[0];
  if(allowed.has(a)){const r=f(U.slice(1));if(r)return r;}
  for(const b of U.slice(1))if(E.some(e=>key(...e)===key(a,b))){
   const r=f(U.filter(x=>x!==a&&x!==b));if(r)return [[a,b],...r];
  }
  return null;
 }
 return f(S);
}
function efficient(blue,S){
 const have=new Set(S),open=new Set(S), adj=new Map(S.map(v=>[v,[]]));
 for(const [u,v] of blue)if(have.has(u)&&have.has(v)){adj.get(u).push(v);adj.get(v).push(u);}
 while(open.size){
  const a=open.values().next().value,C=[a];open.delete(a);
  for(let i=0;i<C.length;i++)for(const b of adj.get(C[i]))if(open.delete(b))C.push(b);
  if(C.length%2===0)continue;
  const isCycle=C.every(v=>adj.get(v).length===2);
  if(isCycle){if(!C.some(v=>v===S[0]||v===S.at(-1)))return false;continue;}
  let v=C.find(v=>adj.get(v).length<2),w=-1,good=false;
  for(let i=0;i<C.length;i++){if(i%2===0&&(v===S[0]||v===S.at(-1)))good=true;
    const u=adj.get(v).find(x=>x!==w);w=v;v=u;}
  if(!good)return false;
 }
 return true;
}
let arcChecks=0,literalChecks=0,noArc=0,found=null,oddFound=null,kept=0;
for(let n=6;n<=30;n++)for(let trial=0;trial<1200;trial++){
 const red=Array.from({length:n},(_,i)=>[i,(i+1)%n]), rc=new Set(red.map(e=>key(...e)));
 const values=Array.from({length:n},(_,i)=>i);
 for(let i=n-1;i>0;i--){const j=rnd(i+1);[values[i],values[j]]=[values[j],values[i]];}
 let chunks=[],index=0;while(index<n){const rem=n-index,len=(rem>=6&&rnd(5))?3+rnd(Math.min(7,rem-5)):rem;chunks.push(values.slice(index,index+len));index+=len;}const k=chunks.filter(w=>w.length%2).length,blue=chunks.flatMap(w=>w.map((u,j)=>[u,w[(j+1)%w.length]]));
 if(blue.some(e=>rc.has(key(...e))))continue;
 kept++;let hit=0;
 for(let a=0;a<n;a++)for(let len=3;len<n;len++){
  const S=Array.from({length:len},(_,i)=>(a+i)%n), y=efficient(blue,S);
  if(n<=11){assert.equal(y,possible(n,blue,S)!==null);literalChecks++;}
  hit+=y;arcChecks++;
 }
 if(!hit){
  noArc++;
  if(!found||(!oddFound&&k>0)){
   const E=new Set(red.concat(blue).map(e=>key(...e)));
   function f(w,U){
    if(!U.length)return w[1]<w.at(-1)&&E.has(key(w.at(-1),w[0]))&&w.some((v,j)=>v!==j)?w:null;
    for(const v of U)if(E.has(key(w.at(-1),v))){const p=f([...w,v],U.filter(x=>x!==v));if(p)return p;}
    return null;
   }
   const alt=f([0],Array.from({length:n-1},(_,j)=>j+1));if(alt){const v={n,blue,alt,blueCycles:chunks.map(w=>w.length)};if(!found)found=v;if(!oddFound&&k>0)oddFound=v;}
  }
 }
}
console.log(JSON.stringify({kept,arcChecks,literalChecks,noArc,found,oddFound}));

const exterior=[8,9,10,11,12].flatMap(x=>[8,9,10,11,12].filter(y=>y>x&&key(x,y)!=="8,10"&&key(x,y)!=="9,11").map(y=>[x,y]));
const cut=[[0,8],[1,9],[4,10],[5,11]];
const Whole=new Set(g.concat(exterior,cut).map(x=>key(...x)));
const P0=[0,6,2,4,10,11,5,3,7,1,9,12,8];
const P1=[0,8,12,9,1,4,10,11,5,3,7,2,6];
for(const w of [P0,P1]){
 assert.equal(new Set(w).size,13);
 assert([...edgeSet(w,true)].every(e=>Whole.has(e)));
 assert(cut.every(x=>edgeSet(w,true).has(key(...x))));
}
assert.notDeepEqual(edgeSet(P0,true),edgeSet(P1,true));
for(let i=0;i<13;i++)assert.equal([...Whole].filter(e=>e.split(',').map(Number).includes(i)).length,4);
assert(exterior.every(([u,v])=>edgeSet(P0,true).has(key(u,v))===edgeSet(P1,true).has(key(u,v))));
console.log(JSON.stringify({sealedFour:[P0,P1]}));
