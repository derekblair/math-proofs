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
const L=Array.from({length:10},()=>new Map());
for(let k=3;k<=9;k++){const E=Array.from({length:k},(_,i)=>edge(i,(i+1)%k));L[k].set(kernel(k,E),{n:k,E});}
for(let k=3;k<9;k++)for(const {n,E} of L[k].values())for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let l=1;l<=9-k;l++){
 if(l===1&&E.some(([u,v])=>u===a&&v===b))continue;
 const p=[a,...Array.from({length:l-1},(_,i)=>n+i),b], F=E.concat(p.slice(1).map((x,i)=>edge(p[i],x))), c=kernel(n+l-1,F);
 if(!L[k+l].has(c))L[k+l].set(c,{n:n+l-1,E:F});
}

const parse=s=>JSON.stringify(JSON.parse(s.replaceAll("(","[").replaceAll(")","]").replaceAll(" ","").replaceAll("'",'"').replaceAll(",]","]")));
function audit(p10text,p11text){
 const p10=new Set(p10text.split("\n").map(x=>x.match(/^(\(.*\)) \d+ \(/)).filter(Boolean).map(([,s])=>parse(s)));
 const p11=new Map(p11text.split("\n").map(x=>x.match(/^(\S+) (\(.*\)) \d+ \(/)).filter(Boolean).map(([,k,s])=>[parse(s),k]));
 if(p10.size!==58||p11.size!==132)throw Error("pin mismatch");
 const near={}, totals={};let covered=0;
 for(let e=3;e<=9;e++){
 totals[e]=L[e].size;
 for(const [key,{n,E}] of L[e]){
  if(p10.has(key)){covered++;continue;}
  if(e!==9)throw Error("P10 small gap");
  const k=p11.get(key), [r,A]=JSON.parse(key), direct=A.filter(z=>z[2]===1);
  const virtual=A.filter(z=>z[2]!==1);
  const supported=z=>direct.some(v=>v[0]===z[0]&&v[1]===z[1]);
  const missing=virtual.filter(z=>!supported(z));
  let rule=undefined;
  if(k==="four-direct-three"&&r===4&&direct.length===3)rule="three-direct <=1.990";
  else if(k==="four-direct-five"&&r===4&&direct.length===5&&missing.length===0)rule="fold then diamond";
  else if(k==="four-direct-four-disjoint"&&r===4&&direct.length===4&&missing.length===0)rule="fold then C4";
  else if(["four-direct-four-disjoint","four-direct-five"].includes(k)&&r===4&&new Set([...direct,...missing].map(v=>v.slice(0,2).join())).size===6&&
     missing.every(z=>z[3]===1)&&new Set(missing.flatMap(z=>z.slice(0,2))).size===2*missing.length)
    rule="matching subdivision <=425/216";
  else if(k==="four-direct-four-adjacent"&&r===4&&direct.length===4&&missing.length===2&&new Set(missing.flatMap(z=>z.slice(0,2))).size===3&&missing.reduce((s,z)=>s+z[2],0)<=6)
    rule="adjacent subdivision <=1.9865";
  else if(k==="parallel-fold-suppress"&&r===5&&virtual.length>=1&&!missing.length)rule="fold then <=8 edges";
  else if(k==="universal-rim-wheel"&&r===5&&direct.filter(z=>z.includes(0)).length>=4)rule="short rim real apex <=71/36";
  else if(k==="spoke-wheel"&&r===5&&missing.length===1&&missing[0][2]===2)rule="three real spokes <=1.983";
  else if(!k&&n===6&&E.length===9){
   const deg=Array.from({length:n},(_,a)=>E.filter(z=>z.includes(a)).length);
   if(deg.some(z=>z!==3))throw Error("cubic support");
   const adj=(a,b)=>E.some(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
   const triangle=deg.some((_,a)=>deg.some((_,b)=>b>a&&adj(a,b)&&deg.some((_,c)=>c>b&&adj(a,c)&&adj(b,c))));
   rule=triangle?"prism <=149/77":"K33 <=1.950";
  }
  if(!rule)throw Error(JSON.stringify({key,k,n,E}));
  (near[rule]??=[]).push(key);
 }}
 if(JSON.stringify(Object.values(totals))!=="[1,1,2,4,7,16,42]"||covered!==58||Object.values(near).reduce((s,a)=>s+a.length,0)!==15)throw Error("inventory totals");
 // Exact (not float) tuning audit. 637/320 - heavy = 1/20,000,000.
 const bnum=180023n,bden=125000n,Mnum=163n,Mden=160n,Tnum=317n,Tden=640n;
 const q=20000000n;const heavy=q*Mnum*(bden+bnum)/(Mden*bden)-q*Tnum/Tden;
 if(heavy!==39812499n||q*637n/320n-heavy!==1n||1n*640n+2n*317n!==637n*2n)throw Error("boat rational");
 return {totals,covered,substitutions:Object.fromEntries(Object.entries(near).map(([k,v])=>[k,v.length])),near};
}

const fs=require("node:fs");const r=audit(fs.readFileSync(process.argv[2]||"P10-INV.log","utf8"),fs.readFileSync(process.argv[3]||"P11-INV.log","utf8"));console.log(JSON.stringify(r));
