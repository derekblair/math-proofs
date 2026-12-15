
function maximize(H, blue, s, t){
 const n=H.length, ring=xs=>xs.map((v,i)=>[v,xs[(i+1)%xs.length]]);
 const key=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
 const be=new Set(blue.flatMap(ring).map(([a,b])=>key(a,b)));
 const adj=Array.from({length:n},()=>[]), bb=Array.from({length:n},()=>[]);
 for(const [a,b] of ring(H).concat(blue.flatMap(ring))){adj[a].push(b);adj[b].push(a);if(be.has(key(a,b))){bb[a].push(b);bb[b].push(a)}}
 let max=-1,Ps=[];
 function dfs(p,U,b){
   let v=p.at(-1);
   if(p.length===n){if(b>max){Ps=[];max=b}if(b===max)Ps.push(p);return}
   for(const w of adj[v])if(!(U>>w&1))dfs([...p,w],U|1<<w,b+(+be.has(key(v,w))));
 }
 dfs([s,t],(1<<s)|(1<<t),0);
 if(Ps.some(p=>adj[s].includes(p.at(-1))))return {closed:true,max,nPath:Ps.length};
 const ids=new Map(Ps.map((p,i)=>[p.join(","),i]));
 let G=Array.from({length:Ps.length},()=>[]), maxStep=0,phases=0;
 for(const [i,p] of Ps.entries()){
   let v=p.at(-1), prev=p.at(-2);
   for(const u of bb[v])if(u!==prev){let j=p.indexOf(u);
     if(j===0||!be.has(key(u,p[j+1])))throw Error("blue improvement or closure");
     let q=p.slice(0,j+1).concat(p.slice(j+1).reverse()),h=ids.get(q.join(","));
     if(h===undefined)throw Error("lost maximum path");
     G[i].push(h);
   }
 }
 for(let i=0;i<Ps.length;i++)if(G[i].length!==(be.has(key(Ps[i].at(-2),Ps[i].at(-1)))?1:2))throw Error("degree");
 let visited=new Set(), comp=0;
 for(let i=0;i<Ps.length;i++)if(!visited.has(i)){
   comp++;let Q=[i];visited.add(i);for(const w of Q)for(const v of G[w])if(!visited.has(v)){visited.add(v);Q.push(v);}
   let Ends=Q.filter(j=>G[j].length===1);
   if(Ends.length!==2)throw Error("cycle");
   const u=Ps[i].at(-1),C=blue.find(xs=>xs.includes(u));
   if(Q.length-1>Math.floor(C.length/2))throw Error("too many rotations");
   maxStep=Math.max(maxStep,Q.length-1);
   for(const j of Ends){
    if(C.length%2)continue;
    const P=Ps[j],last=P.at(-1), pe=new Set(P.slice(1).map((w,i)=>key(P[i],w)));
    if(!C.every((x,k)=>[C[(k+C.length-1)%C.length],C[(k+1)%C.length]].filter(y=>pe.has(key(x,y))).length===1))continue;
    phases++;
    const other=Ends.find(x=>x!==j),P2=Ps[other],pe2=new Set(P2.slice(1).map((w,i)=>key(P2[i],w)));
    if(P2.at(-1)!==last||Q.length-1!==C.length/2||!ring(C).every(([x,y])=>pe.has(key(x,y))!==pe2.has(key(x,y))))throw Error("phase flip");
    const first=P.find(x=>C.includes(x));
    if(C.indexOf(first)%2===C.indexOf(last)%2)throw Error("same parity attachment");
   }
 }
 return {closed:false,nPath:Ps.length,max,comp,maxStep,phases};
}
function replayMax(){
 const H=Array.from({length:12},(_,i)=>i);
 const cases=[[[0,8,4],[2,6,10],[7,1,5,3,9,11]],[[0,2,6],[10,8,4],[5,7,11,1,9,3]],[[0,2,4],[6,8,10],[1,5,9,3,11,7]]];
 let outcomes=[],total=0,phases=0,open=0;
 for(let k=0;k<cases.length;k++)for(let s=0;s<H.length;s++)for(let side of [1,-1]){
    const t=(s+side+12)%12, r=maximize(H,cases[k],s,t);total++;
    if(!r.closed){open++;phases+=r.phases;outcomes.push({k,s,t,...r});}
 }
 return {total,open,phases,outcomes};
}

function literalAugmentFixture(H,blue,wantParity){
 const n=H.length,ring=xs=>xs.map((v,i)=>[v,xs[(i+1)%xs.length]]);
 const key=(a,b)=>Math.min(a,b)*n+Math.max(a,b), be=new Set(blue.flatMap(ring).map(([a,b])=>key(a,b)));
 const adj=Array.from({length:n},()=>[]), E=[];
 for(const [a,b] of ring(H).concat(blue.flatMap(ring))){adj[a].push(b);adj[b].push(a);}
 function check(P0,s) {
  const v=P0.at(-1),C=blue.find(xs=>xs.includes(v));
  if(C.length%2!==wantParity)return;
  const bset=new Set(P0.slice(1).map((u,i)=>key(P0[i],u)).filter(e=>be.has(e)));
  const co=c=>C.filter(x=>bset.has(key(c,x))).length;
  if(!C.every(x=>co(x)===(wantParity&&x===v?0:1)))return;
  let first=P0.findIndex(x=>C.includes(x)), u=P0[first];if(!wantParity&&C.indexOf(v)%2!==C.indexOf(u)%2)return;
  let P=[...P0],Q=[P],kind="none";let dir=1;
  if(!wantParity&&bset.has(key(v,C[(C.indexOf(v)+1)%C.length])))dir=-1;
  for(let i=0;i<C.length;i++){
    let t=P.at(-1), j=C.indexOf(t),w=C[(j+dir+C.length)%C.length],pos=P.indexOf(w);
    if(pos===0){kind="closure";break;}
    if(pos===P.length-2)throw Error("used sweep edge");
    const d=+be.has(key(w,P[pos+1]));
    P=P.slice(0,pos+1).concat(P.slice(pos+1).reverse());Q.push(P);
    if(!d){kind="improve";break;}
  }
  if(kind==="none")throw Error("sweep wrapped despite entry constraint");
  return {u,C,kind,Q,neutral:Q.length-1-(kind==="improve"?1:0)};
 }
 for(let s of H)for(let t of [(s+1)%n,(s+n-1)%n]){
  let best;
  function dfs(p,S){if(p.length===n){let r=check(p,s);if(r&&(!best||r.neutral>best.neutral))best=r;return;}
    for(let u of adj[p.at(-1)])if(!(S>>u&1))dfs([...p,u],S|1<<u);}
  dfs([s,t],(1<<s)|(1<<t));
  if(best&&best.neutral>=1)E.push({s,t,...best});
 }
 E.sort((a,b)=>b.neutral-a.neutral);return E[0];
}

const H=Array.from({length:12},(_,i)=>i),B=[[0,8,4],[2,6,10],[7,1,5,3,9,11]];
const replay=replayMax();if(replay.total!==72||replay.open!==11)throw Error("bad fixture totals");
const odd=literalAugmentFixture(H,B,1),even=literalAugmentFixture(H,B,0);
if(odd.kind!=="improve"||even.kind!=="improve"||odd.neutral!==1||even.neutral!==1)throw Error("bad augmentation");
console.log(JSON.stringify({replay,odd,even}));
