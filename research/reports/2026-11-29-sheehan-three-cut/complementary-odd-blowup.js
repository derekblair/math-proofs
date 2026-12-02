const U=[...Array(5).keys()], pe=U.flatMap(i=>[[i,(i+1)%5],[i,5+i],[5+i,5+(i+2)%5]]);
const V=[...Array(15).keys()], L=V.flatMap((u,i)=>V.slice(i+1).filter(v=>pe[u].some(x=>pe[v].includes(x))).map(v=>[u,v]));
const adj=V.map(u=>L.filter(e=>e.includes(u)).map(e=>e.find(v=>v!==u)));
let triples=0,H=0,decomp=0, representative=null, minCycles=15,hist={},pairs={},detail={};
for(let a of V)for(let b of V)for(let c of V)if(a<b&&b<c){
 const rem=V.filter(x=>![a,b,c].includes(x));let seen=new Set([rem[0]]);
 for(let x of seen)for(let y of adj[x])if(rem.includes(y))seen.add(y);
 if(seen.size!==12)throw Error("not 4-connected");triples++;
}
const key=(u,v)=>Math.min(u,v)*15+Math.max(u,v);
function scan(P,mask){
 if(P.length===15){
  if(P[1]>P[14]||!adj[P[14]].includes(0))return;
  H++;representative??=P;let p=[P[1],P[14]].join(",");pairs[p]=(pairs[p]??0)+1;
  const used=new Set(P.map((u,i)=>key(u,P[(i+1)%15]))), seek=new Set(V);
  let cycles=0, atV=0;
  while(seek.size){
   ++cycles;let C=new Set([seek.values().next().value]);
   for(let u of C)for(let v of adj[u])if(!used.has(key(u,v)))C.add(v);
   if(C.has(0))atV=C.size;for(let u of C)seek.delete(u);
  }
  detail[p]??={};detail[p][atV]=(detail[p][atV]??0)+1;if(cycles===1)decomp++;hist[cycles]=(hist[cycles]??0)+1;
  minCycles=Math.min(minCycles,cycles);return;
 }
 for(let v of adj[P.at(-1)])if(!(mask>>v&1))scan(P.concat(v),mask|(1<<v));
}
scan([0],1);
if(H!==160||hist[2]!==160||decomp||adj.some(q=>q.length!==4)||L.length!==30)throw Error("module property failure");
console.log({triples,H,decomp,minCycles,hist,pairs,representative,ports:adj[0],lineVertices:pe});

const W=V.slice(1), cl=L.filter(([a,b])=>a!==0&&b!==0), ports=adj[0];
const target=V.map(u=>ports.includes(u)?1:2), left=V.map(u=>cl.filter(e=>e.includes(u)).length), good=V.map(()=>0), pick=[];
const cnt4={}, evenPairs={};
function comps(W,E){let S=new Set(W),C=[];while(S.size){let U=new Set([S.values().next().value]);for(let u of U)for(let e of E)if(e.includes(u))U.add(e.find(v=>v!==u));for(let u of U)S.delete(u);C.push([...U]);}return C;}
function mask4(j){
 if(j===cl.length){
  let red=cl.filter((_,i)=>pick[i]),blue=cl.filter((_,i)=>!pick[i]),C=comps(W,red);
  if(C.length!==2||C.some(a=>a.filter(u=>ports.includes(u)).length!==2))return;
  const sig=comps(W,blue).map(a=>a.length).sort((a,b)=>a-b).join("+");
  cnt4[sig]=(cnt4[sig]??0)+1;
  if(!sig.split("+").some(z=>Number(z)%2)){
   const p=C.map(a=>a.filter(u=>ports.includes(u)).sort((a,b)=>a-b).join(",")).sort().join("|");evenPairs[p]=(evenPairs[p]??0)+1;
  }
  return;
 }
 let [a,b]=cl[j];left[a]--;left[b]--;
 for(let z of [0,1])if([a,b].every(u=>good[u]+z<=target[u]&&good[u]+z+left[u]>=target[u])){
  good[a]+=z;good[b]+=z;pick[j]=z;mask4(j+1);good[a]-=z;good[b]-=z;
 }
 left[a]++;left[b]++;
}
mask4(0);
if(JSON.stringify(Object.keys(evenPairs))!==JSON.stringify(["1,12|3,4"]))throw Error("cut4 pairing");
const cross=Object.entries(detail).filter(([k])=>!["1,12","3,4"].includes(k));
if(cross.length!==4||cross.some(([k,d])=>JSON.stringify(d)!==JSON.stringify({12:24})))throw Error("cut2 cross");
console.log({cut2:detail,cut4:cnt4,evenPairs});

const modules=8, data=[], X=[], M=[], external=[], witness=[];
for(let i=0;i<modules;i++){
 const vals=i%2===0?V.slice(1):[0,1,2,3,4,5,6];
 const phi=new Map(vals.map(u=>[u,X.length++]));
 const es=i%2===0?cl:vals.slice(0,4).flatMap(a=>vals.slice(4).map(b=>[a,b]));
 const p=i%2===0?([1,12,3,4]):([0,1,2,3]);
 let rootPath;
 if(i%2===0){
   function step(T){
    if(T.length===14)return T.at(-1)===3?T:null;
    for(let v of adj[T.at(-1)])if(v!==0&&!T.includes(v)){let t=step(T.concat(v));if(t)return t;}
   }
   rootPath=step([1]);
 }else rootPath=[0,4,1,5,3,6,2];
 if(!rootPath)throw Error("path unavailable");
 data.push({p:p.map(x=>phi.get(x)),path:rootPath.map(x=>phi.get(x))});
 M.push(...es.map(e=>e.map(x=>phi.get(x))));
}
const graphV=[...Array(X.length).keys()];
for(let i=0;i<modules;i++)for(let j=0;j<2;j++)external.push([data[i].p[2+j],data[(i+1)%modules].p[j]]);
const G=M.concat(external), A=graphV.map(v=>G.filter(e=>e.includes(v)).map(e=>e.find(u=>u!==v)));
const ck=e=>e.slice().sort((a,b)=>a-b).join(",");
const cyc=P=>P.map((v,i)=>[v,P[(i+1)%P.length]]);
const GA=new Set(G.map(ck)), hp=data.flatMap(m=>m.path), h=cyc(hp), hkey=new Set(h.map(ck));
if(GA.size!==2*graphV.length||A.some(a=>a.length!==4)||new Set(hp).size!==graphV.length||h.some(e=>!GA.has(ck(e))))throw Error("bad blown-up graph");
const blue=comps(graphV,G.filter(e=>!hkey.has(ck(e)))).map(x=>x.length).sort((a,b)=>a-b);
if(blue.join()!=="3,3,3,3,72")throw Error("wrong complementary cycle type");
let checked=0;
for(let a of graphV)for(let b of graphV)for(let c of graphV)if(a<b&&b<c){
 let U=new Set([graphV.find(v=>v!==a&&v!==b&&v!==c)]);for(let v of U)for(let w of A[v])if(w!==a&&w!==b&&w!==c)U.add(w);
 if(U.size!==graphV.length-3)throw Error("found 3cut");checked++;
}
if(checked!==95284)throw Error("wrong triple count");
console.log({graphOrder:graphV.length,checked,blue,HamiltonCycle:hp});
