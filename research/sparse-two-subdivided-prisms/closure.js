function run(knownText,addPair,addPath,addOuter,addAdj,addRim,addPrisms){
const perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[x,...t])):[[]],edge=(a,b)=>[Math.min(a,b),Math.max(a,b)],cmp=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i]; return 0;};
function kernel(n,E){
 const adj=Array.from({length:n},()=>[]); for(const [a,b] of E){adj[a].push(b);adj[b].push(a);}
 const hubs=adj.map((v,i)=>v.length>2?i:-1).filter(x=>x>=0);
 if(!hubs.length)return JSON.stringify(["cycle",n]);
 const seg=[],used=new Set();
 for(const a of hubs)for(const b of adj[a]){
  if(used.has(edge(a,b).join()))continue;let u=a,v=b,k=1;used.add(edge(u,v).join());
  while(adj[v].length===2){[u,v]=[v,adj[v].find(x=>x!==u)];used.add(edge(u,v).join());k++;}
  if(a===v)return false;
  seg.push([a,v,k]);
 }
 let best=null;
 for(const p of perms(hubs)){
  const arr=seg.map(([u,v,k])=>[...edge(p.indexOf(u),p.indexOf(v)),k]).sort(cmp), cnt=[];
  for(const a of arr){if(cnt.length&&a.every((x,i)=>x===cnt.at(-1)[i]))cnt.at(-1)[3]++;else cnt.push([...a,1]);}
  const k=JSON.stringify([hubs.length,cnt]);if(best===null||k<best)best=k;
 }
 return best;
}
const L=Array.from({length:11},()=>new Map());
for(let k=3;k<=10;k++){const E=Array.from({length:k},(_,i)=>edge(i,(i+1)%k));L[k].set(kernel(k,E),{n:k,E});}
for(let k=3;k<10;k++)for(const {n,E} of L[k].values())for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let l=1;l<=10-k;l++){
 if(l===1&&E.some(([u,v])=>u===a&&v===b))continue;
 const p=[a,...Array.from({length:l-1},(_,i)=>n+i),b], F=E.concat(p.slice(1).map((x,i)=>edge(p[i],x))), c=kernel(n+l-1,F);
 if(!L[k+l].has(c))L[k+l].set(c,{n:n+l-1,E:F});
}
const known=new Map(knownText.trim().split("\n").map(x=>x.match(/^(\S+) (\(.*\)) \d+ \(/)).filter(Boolean).map(([,a,b])=>[b.replaceAll("(","[").replaceAll(")","]").replaceAll(" ","").replaceAll("'",'"').replaceAll(",]","]"),a]));
const un=new Set(),apex=new Set();
for(const [s,{n,E}] of L[10]){
 if(n===5){un.add(s);continue;}
 if(n<=6||known.has(s))continue;
 const [h,arms]=JSON.parse(s);
 if(arms.some(([a,b,l])=>l===1&&arms.some(([c,d,z])=>a===c&&b===d&&z>=2)))continue;
 un.add(s);
 if(h!==5)continue;
 const deg=Array.from({length:h},(_,a)=>arms.filter(([u,v,l])=>l===1&&(a===u||a===v)).length);
 if(deg.includes(4))apex.add(s);
}
if(L[10].size!==111||un.size!==25||apex.size!==3)throw Error("inventory");
function bicon(n,E){
 let a=Array.from({length:n},()=>[]);for(const [u,v] of E){a[u].push(v);a[v].push(u);}
 for(let k=0;k<n;k++){
  let S=new Set([k,(k+1)%n]),stk=[(k+1)%n];
  while(stk.length)for(const v of a[stk.pop()])if(!S.has(v)){S.add(v);stk.push(v);}
  if(S.size!==n)return false;
 }
 return true;
}
const matching=new Set();
for(const k of un){
 const [h,arms]=JSON.parse(k);
 if(h!==4||arms.length!==6||arms.some(t=>t[3]!==1)||new Set(arms.map(([a,b])=>a+","+b)).size!==6)continue;
 const v=arms.filter(t=>t[2]>1),ends=v.flatMap(t=>t.slice(0,2));
 if(v.length&&new Set(ends).size===ends.length)matching.add(k);
}
if(matching.size!==3)throw Error("matching count");
const adjacent=new Set();
for(const k of un){
 const [h,arms]=JSON.parse(k);
 if(h!==4||arms.length!==6||arms.some(t=>t[3]!==1)||new Set(arms.map(([a,b])=>a+","+b)).size!==6)continue;
 const v=arms.filter(t=>t[2]>1),ends=v.flatMap(t=>t.slice(0,2));
 if(v.length===2&&new Set(ends).size===3)adjacent.add(k);
}
if(adjacent.size!==2)throw Error("adjacent count");
const target="[5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,1,1],[2,4,1,1],[3,4,2,2]]]";
if(!un.has(target))throw Error("Missing source");
const rim="[4,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,2,1],[1,3,2,1],[2,3,3,1]]]";
if(!un.has(rim))throw Error("Missing rim source");
const one="[5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[0,4,3,1],[1,2,1,1],[1,3,1,1],[2,4,1,1],[3,4,1,1]]]";if(!un.has(one))throw Error("missing new support");
const multi="[5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,2,1],[1,3,2,1],[1,4,1,1],[2,4,1,1],[3,4,1,1]]]";if(!un.has(multi))throw Error("uncovered target");
const preMissing=new Set([...un].filter(s=>!apex.has(s)&&!matching.has(s)&&!adjacent.has(s)&&s!==target&&s!==rim&&s!==one)),missing=new Set([...preMissing].filter(s=>s!==multi&&s!=="[6,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,4,1,1],[1,5,1,1],[2,4,1,1],[2,5,1,1],[3,4,1,1],[3,5,2,1]]]"&&s!=="[5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,3,2,1],[1,4,2,1],[2,4,1,1],[3,4,1,1]]]"&&s!=="[4,[[0,1,1,1],[0,2,2,2],[1,3,2,2],[2,3,1,1]]]"&&s!=="[4,[[0,1,1,1],[0,2,2,1],[0,3,2,1],[1,2,2,1],[1,3,2,1],[2,3,1,1]]]"&&(!addPrisms||(s!==prismRim&&s!==prismVert))&&(!addRim||s!==rimKey)&&(!addAdj||s!==adjKey)&&(!addOuter||s!==outerKey)&&(!addPath||s!==pathKey)&&(!addPair||(s!=="[5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[0,4,2,1],[1,2,1,1],[1,3,1,1],[2,4,1,1],[3,4,2,1]]]"&&s!=="[5,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[0,4,2,1],[1,2,1,1],[1,3,2,1],[2,4,1,1],[3,4,1,1]]]")))),newInj=[],preInj=[],barriers=[];
let oldTotal=0, newTotal=0, noK5=0;
for(const [s,{n,E}] of L[10]){
 const bad=new Set();
 const seen=new Set();
 function rec(x,q){
  if(x.length!==n){for(let a=0;a<=q;a++){x.push(a);rec(x,Math.max(q,a+1));x.pop();}return;}
  if(q<5)return;
  const F=E.map(([a,b])=>edge(x[a],x[b]));
  if(F.some(([a,b])=>a===b)||new Set(F.map(e=>e.join())).size!==10)return;
  if(!bicon(q,F))return;
  const k=kernel(q,F);if(un.has(k))bad.add(k);
 }
 rec([],0);
 if(!bad.size)oldTotal++;
 if([...bad].every(s=>!preMissing.has(s)))preInj.push(s);
 if([...bad].some(s=>preMissing.has(s))&&[...bad].every(s=>!missing.has(s)))newInj.push({n,E,s,sources:[...bad]});
 if([...bad].every(s=>!missing.has(s)))newTotal++;
 if([...bad].every(k=>!String(known.get(k)).includes("K5")))noK5++;
 barriers.push({n,E,s,bad:[...bad]});
}
return {literalPrismRim:kernel(7,[[0,6],[6,1],[0,2],[1,2],[3,4],[3,5],[4,5],[0,3],[1,4],[2,5]]),literalPrismVert:kernel(7,[[0,1],[0,2],[1,2],[3,4],[3,5],[4,5],[0,3],[1,4],[2,6],[6,5]]),literalRim:kernel(8,[[0,1],[0,2],[1,2],[0,4],[4,3],[1,5],[5,3],[2,6],[6,7],[7,3]]),literalAdj:kernel(8,[[0,1],[0,2],[0,4],[4,3],[1,5],[5,2],[1,6],[6,3],[2,7],[7,3]]),literalOuter:kernel(8,[[0,1],[1,2],[2,3],[0,4],[4,2],[0,5],[5,6],[6,3],[1,7],[7,3]]),literal:kernel(8,[[0,1],[1,2],[2,3],[0,4],[4,2],[0,5],[5,3],[1,6],[6,7],[7,3]]),missing:[...missing],literalA:kernel(7,[[0,1],[0,2],[0,3],[1,2],[1,3],[0,4],[4,5],[2,5],[3,6],[5,6]]),literalB:kernel(7,[[0,1],[0,2],[0,3],[1,2],[1,6],[6,3],[2,4],[3,4],[0,5],[5,4]]),oldTotal,newTotal,remainingHom:missing.size,noK5,newInj,preInj:preInj.length,multi,one,rim,target,adjacent:[...adjacent],matching:[...matching],apex:[...apex],barriers};
}
const pathKey="[4,[[0,1,1,1],[0,2,1,1],[0,3,2,1],[1,2,3,1],[1,3,1,1],[2,3,2,1]]]";
const outerKey="[4,[[0,1,1,1],[0,2,1,1],[0,3,2,1],[1,2,2,1],[1,3,1,1],[2,3,3,1]]]";
const adjKey="[4,[[0,1,1,1],[0,2,1,1],[0,3,2,1],[1,2,2,1],[1,3,2,1],[2,3,2,1]]]";
const rimKey="[4,[[0,1,1,1],[0,2,1,1],[0,3,2,1],[1,2,1,1],[1,3,2,1],[2,3,3,1]]]";
const P1="[6,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,4,1,1],[2,5,1,1],[3,4,1,1],[3,5,1,1],[4,5,2,1]]]",P2="[6,[[0,1,1,1],[0,2,1,1],[0,3,1,1],[1,2,1,1],[1,4,1,1],[2,5,2,1],[3,4,1,1],[3,5,1,1],[4,5,1,1]]]";
const prismRim=P1,prismVert=P2,fs=require("node:fs"), txt=fs.readFileSync(process.argv[2]||"P11-INV.log","utf8"), old=run(txt,true,true,true,true,true,false), up=run(txt,true,true,true,true,true,true);
const before=new Set(old.newInj.map(t=>t.s)), just=up.newInj.filter(t=>!before.has(t.s));
if(old.newTotal!==102||111-old.remainingHom!==108||111-up.remainingHom!==110||up.literalPrismRim!==prismRim||up.literalPrismVert!==prismVert)throw Error(JSON.stringify([up.literalPrismRim,up.literalPrismVert]));
console.log(JSON.stringify({old:{hom:111-old.remainingHom,inj:old.newTotal},new:{hom:111-up.remainingHom,inj:up.newTotal},added:just,remaining:up.missing,remainingInj:up.barriers.filter(x=>x.bad.some(y=>up.missing.includes(y))).map(x=>x.s)}));
