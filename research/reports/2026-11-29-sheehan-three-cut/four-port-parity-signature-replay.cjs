const assert=(p,m)=>{if(!p)throw Error(m)};
const pairs=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],match=[[[0,1],[2,3]],[[0,2],[1,3]],[[0,3],[1,2]]];
const pc=([[0,5],[1,4],[2,3]]);
function signature(n,edges,ports){
 const pindex=new Map(ports.map((x,i)=>[x,i])),D=new Int8Array(n),count=Array.from({length:edges.length+1},()=>new Uint32Array(10));let valid=0;
 for(let mask=0;mask<2**edges.length;mask++){
  D.fill(0);let ok=true;for(let i=0;i<edges.length;i++)if(mask>>i&1){let [u,v]=edges[i];if(++D[u]>2||++D[v]>2){ok=false;break;}}
  if(!ok)continue;
  let ends=[];for(let v=0;v<n;v++){if(D[v]===2)continue;if(D[v]===1&&pindex.has(v)){ends.push(pindex.get(v));continue;}ok=false;break;}
  if(!ok||![0,2,4].includes(ends.length))continue;
  const par=Array.from({length:n},(_,i)=>i),root=v=>{while(par[v]!==v)v=par[v];return v;};
  for(let i=0;i<edges.length;i++)if(mask>>i&1){let [x,y]=edges[i],a=root(x),b=root(y);par[a]=b;}
  const cc=new Set(Array.from({length:n},(_,i)=>root(i))).size;let type=-1;
  if(ends.length===0&&cc===1)type=9;
  if(ends.length===2&&cc===1){ends.sort((a,b)=>a-b);type=pairs.findIndex(p=>p[0]===ends[0]&&p[1]===ends[1]);}
  if(ends.length===4&&cc===2){type=6+match.findIndex(m=>m.every(([a,b])=>root(ports[a])===root(ports[b]))&&root(ports[m[0][0]])!==root(ports[m[1][0]]));if(type===5)type=-1;}
  if(type<0)continue;
  valid++;count[0][type]++;for(let i=0;i<edges.length;i++)if(mask>>i&1)count[i+1][type]++;
 }
 return {count:count.map(a=>Array.from(a)),valid};
}
function bits(a){return a.reduce((s,v,i)=>s|((v&1)<<i),0)}
function permute(v,p){
 let w=(v>>9&1)<<9;
 for(let i=0;i<6;i++){let [a,b]=pairs[i].map(x=>p[x]);if(a>b)[a,b]=[b,a];let j=pairs.findIndex(e=>e[0]===a&&e[1]===b);w|=(v>>i&1)<<j;}
 for(let i=0;i<3;i++){const m=match[i].map(e=>e.map(x=>p[x]).sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]);let j=match.findIndex(mm=>JSON.stringify(mm)===JSON.stringify(m));assert(j>=0,'match');w|=(v>>(i+6)&1)<<(j+6);}
 return w;
}
function perms(a){if(!a.length)return [[]];return a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p]));}
const P=perms([0,1,2,3]);
const basis=(n)=>({rows:Array(n).fill(0),witnesses:[],add(v,w){let x=v;for(let i=n-1;i>=0;i--)if(x>>i&1){if(this.rows[i])x^=this.rows[i];else{this.rows[i]=x;this.witnesses.push({v,...w});return true;}}return false;}});
const U=basis(9),M=basis(10);
let stats={sampled:0,validCovers:0,unmarkedChecks:0,markedChecks:0,edgeMarks:0,by:[]};
function test(n,E,ports){
 const deg=Array(n).fill(0);for(const [a,b] of E){deg[a]++;deg[b]++;}assert(deg.every((d,i)=>d===(ports.includes(i)?2:3)),'cubic signature');
 const {count,valid}=signature(n,E,ports);stats.sampled++;stats.validCovers+=valid;
 for(let k=0;k<count.length;k++){const v=bits(count[k]);for(let i=0;i<3;i++){const q=(v>>(6+(i+1)%3)&1)^(v>>(6+(i+2)%3)&1),a=v>>pc[i][0]&1,b=v>>pc[i][1]&1,h=v>>9&1;
 if(k===0){assert(a===q&&b===q,'unmarked port parity');stats.unmarkedChecks++;}
 else{assert((a^b^q^h)===0,'marked cap parity');stats.markedChecks++;}
 }
 if(k)stats.edgeMarks++;
 for(const p of P){const w=permute(v,p);const pp=Array(4);for(let i=0;i<4;i++)pp[p[i]]=ports[i];
 const witness={n,E,ports:pp,mark:k?E[k-1]:null,counts:count[k]};
 if(k===0)U.add(w&511,witness);else M.add(w,witness);
 }
 }
}
let seed=31569;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>7)%n};
test(4,[[0,1],[1,2],[2,3],[3,0]],[0,1,2,3]);
for(let n=6;n<=12;n+=2){
 const target=20;let done=0;
 for(let try1=0;try1<20000&&done<target;try1++){
  let a=Array.from({length:n+2},(_,i)=>i);for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}
  const N=n+2,E=Array.from({length:N},(_,i)=>[i,(i+1)%N]),S=new Set(E.map(([u,v])=>u<v?u+','+v:v+','+u));let ok=true;
  for(let i=0;i<N;i+=2){let u=a[i],v=a[i+1],key=u<v?u+','+v:v+','+u;if(S.has(key)){ok=false;break;}E.push([u,v]);}if(!ok)continue;
  // delete adjacent red vertices N-2,N-1; require distinct other neighbor ports.
  const ports=E.filter(([u,v])=>(u>=n)!==(v>=n)).map(([u,v])=>Math.min(u,v));if(new Set(ports).size!==4)continue;
  test(n,E.filter(([u,v])=>u<n&&v<n),ports);done++;
 }
 stats.by.push([n,done,U.witnesses.length,M.witnesses.length]);
}
console.log(JSON.stringify({stats,U:U.witnesses,M:M.witnesses}));