// Independent block-state and port-connectivity check, then literal graph lifts.
const blueCycles=[[0,3,1,5],[2,6,4,7]],redPaths=[[0,1],[2,3,4,5,6,7]],altPaths=[[0,3,1],[2,6,5,4,7]],ports=[0,1,2,7];
const blueEdges=blueCycles.flatMap(c=>c.map((a,i)=>[a,c[(i+1)%c.length]]));
const redEdges=redPaths.flatMap(p=>p.slice(1).map((b,i)=>[p[i],b]));
const localEdges=[...redEdges,...blueEdges];
let states=[];
for(let s=0;s<256;s++){
  let sel=v=>!!(s>>v&1),dom=v=>blueEdges.some(([a,b])=>a===v&&sel(b)||b===v&&sel(a));
  if(redEdges.every(([a,b])=>(!sel(a)||!sel(b)&&dom(b))&&(!sel(b)||!sel(a)&&dom(a))))states.push(s);
}
if(String(states)!=="0,165,166"||states.slice(1).some(s=>ports.filter(v=>s>>v&1).length!==3))throw Error("wrong states");
let portChecks=0;
for(let removed=0;removed<256;removed++){
  let k=Array.from({length:8},(_,i)=>i).filter(i=>removed>>i&1).length;
  if(k>3)continue;
  let alive=Array.from({length:8},(_,i)=>i).filter(i=>!(removed>>i&1));
  for(let root of alive){
    let reached=new Set([root]),work=[root];
    while(work.length){let v=work.pop();for(let [a,b] of localEdges){let u=a===v?b:b===v?a:-1;if(u>=0&&alive.includes(u)&&!reached.has(u)){reached.add(u);work.push(u)}}}
    if(ports.filter(x=>reached.has(x)).length<4-k)throw Error("port property");
    portChecks++;
  }
}
let seed=912;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32}
function randomOrder(m){let p=Array.from({length:m},(_,i)=>i);for(let i=m-1;i>0;i--){let j=Math.floor(rnd()*(i+1));[p[i],p[j]]=[p[j],p[i]]}return p}
let graphs=0,tripleChecks=0,alternateChecks=0,weakChecks=0;
for(let m=2;m<=7;m++)for(let trial=0;trial<3;trial++){
  // Union of two labelled Hamilton circuits; for m=2, each circuit has two parallel edges.
  const base=[randomOrder(m),randomOrder(m)].flatMap(c=>c.map((a,i)=>[a,c[(i+1)%m]]));
  let adj=Array.from({length:m},()=>[]);
  base.forEach(([a,b],e)=>{adj[a].push([b,e]);adj[b].push([a,e])});
  // Euler circuit by a stack; recover visits from reversed circuit.
  let seen=new Set(),stack=[0],tour=[];
  while(stack.length){let v=stack.at(-1),z=adj[v].find(([,e])=>!seen.has(e));if(z){seen.add(z[1]);stack.push(z[0])}else tour.push(stack.pop())}
  tour.reverse();tour.pop();
  if(tour.length!==2*m)throw Error("bad Euler");
  let visit=Array(m).fill(0),segments=tour.map(v=>[v,visit[v]++]);
  if(visit.some(x=>x!==2))throw Error("visit count");
  function word(mask){return segments.flatMap(([v,j])=>((mask>>v&1)?altPaths:redPaths)[j].map(x=>8*v+x))}
  let H=word(0),n=8*m,red=H.map((a,i)=>[a,H[(i+1)%n]]),blue=Array.from({length:m},(_,i)=>blueEdges.map(([a,b])=>[8*i+a,8*i+b])).flat();
  let key=(a,b)=>a<b?a+":"+b:b+":"+a,edges=new Set([...red,...blue].map(([a,b])=>key(a,b)));
  if(edges.size!==2*n||new Set(H).size!==n)throw Error("nonsimple");
  let G=Array.from({length:n},()=>[]);
  for(let [a,b] of [...red,...blue]){G[a].push(b);G[b].push(a)}
  if(G.some(a=>new Set(a).size!==4))throw Error("degree");
  let signatures=new Set();
  for(let s=0;s<1<<m;s++){
    let w=word(s),es=w.map((a,i)=>key(a,w[(i+1)%n]));
    if(new Set(w).size!==n||es.some(e=>!edges.has(e)))throw Error("bad alternate");
    let sig=es.sort().join("|");if(signatures.has(sig))throw Error("duplicate cycle");
    signatures.add(sig);alternateChecks++;
  }
  // Literal graph connectivity after every triple deletion.
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    let seen=new Uint8Array(n);seen[a]=seen[b]=seen[c]=1;let root=0;while(seen[root])root++;
    let work=[root],count=1;seen[root]=1;
    while(work.length){let v=work.pop();for(let u of G[v])if(!seen[u]){seen[u]=1;work.push(u);count++}}
    if(count!==n-3)throw Error("3-cut");tripleChecks++;
  }
  // Literal weak-witness enumeration for the small lifts, independent of block counting.
  if(m<=3){
    let bg=Array.from({length:n},()=>[]);
    for(let [a,b] of blue){bg[a].push(b);bg[b].push(a)}
    let sel=new Uint8Array(n);
    function walk(i,count){
      if(i===n){
        if(!count)return;
        for(let j=0;j<n;j++)if(sel[H[(j+n-1)%n]]||sel[H[(j+1)%n]])if(!bg[H[j]].some(x=>sel[x])){weakChecks++;return}
        throw Error("actual weak witness");
      }
      walk(i+1,count);
      if((i===0||!sel[H[i-1]])&&(i!==n-1||!sel[H[0]])){sel[H[i]]=1;walk(i+1,count+1);sel[H[i]]=0}
    }walk(0,0);
  }
  graphs++;
}
console.log({states,portChecks,graphs,tripleChecks,alternateChecks,weakChecks,status:"PASS"});
