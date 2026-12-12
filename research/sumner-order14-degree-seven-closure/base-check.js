
"use strict";
const needIn=[0,1,2,4,6,8,13]; // Ai–Lian general bound at order six.
function partitions(total,pieces,min=1){
 if(!pieces)return total===0?[[]]:[];
 const out=[];
 for(let k=min;k*pieces<=total;k++)
  for(const Q of partitions(total-k,pieces-1,k))out.push([k,...Q]);
 return out;
}
function fits(K,pool){
 let seats=pool;
 for(const k of K.slice().sort((a,b)=>b-a)){
  if(seats<needIn[k])return false;
  seats-=k;
 }
 return true;
}
function checkForests(){
 const f={};
 for(let s=1;s<=4;s++){
  const bMin=s===4?8:7;
  const sizes=Array.from({length:12-bMin},(_,i)=>i+bMin);
  const incoming=Math.min(...sizes.map(b=>26-b-Math.min(2,5*b-b*(b-1)/2)));
  let cases=0;
  for(let k=7;k<=13-s;k++)for(const P of partitions(13-s,k)){
   if(!fits(P,incoming))throw Error('missing inbound partition '+s+' '+P);
   cases++;
  }
  f[s]={incoming,cases};
 }
 return f;
}
function embed(edges,D){
 const P=new Int8Array(5).fill(-1);
 function search(i,used){
  if(i===5)return true;
  for(let v=0;v<7;v++){
   if(used>>v&1)continue;
   P[i]=v;
   if(edges.every(([a,b])=>a>i||b>i||(D[P[a]]>>P[b]&1))&&search(i+1,used|1<<v))return true;
  }
  return false;
 }
 return search(0,0);
}
function smallBench(){
 const fixed=[[0,1],[0,2],[0,3],[4,0],[5,0],[6,0],[1,2],[2,3],[3,1]];
 const edges=[];
 for(let u=0;u<7;u++)for(let v=u+1;v<7;v++)
  if(!fixed.some(([a,b])=>(a===u&&b===v)||(a===v&&b===u)))edges.push([u,v]);
 const out=[];
 for(const [u,v] of [[1,2],[2,1]])out.push([[0,1],[0,3],[0,4],[u,v]]);
 for(const pair of [[[1,2],[1,3]],[[1,2],[2,3]]])for(let z=0;z<4;z++)
  out.push([[0,1],[0,4],...pair.map((x,i)=>(z>>i&1)?x.slice().reverse():x)]);
 let valid=0,instances=0,subsetMasks=[];
 for(let m=0;m<1<<edges.length;m++){
  const D=new Int8Array(7);
  for(const [u,v] of fixed)D[u]|=1<<v;
  for(const [i,[u,v]] of edges.entries()){
   if(m>>i&1)D[u]|=1<<v;else D[v]|=1<<u;
  }
  if(D.some((b,x)=>D.some((c,y)=>x<y&&!(b&c))))continue;
  valid++;subsetMasks.push(m);
  for(const T of out){if(!embed(T,D))throw Error('missing outbound rooted tree '+m);instances++;}
 }
 if(!valid||instances!==10*valid)throw Error('incomplete control');
 return {freeEdges:edges.length,valid,instances,subsetMasks};
}
function counts(){
 const choose=(n,k)=>{let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-k+i)/BigInt(i);return z;};
 const R=[0,1];
 // Multisets of the rooted oriented branch types, with attachment sign fixed.
 function ways(items,vertices,pieces,factor=1){
  let A=Array.from({length:vertices+1},()=>Array(pieces+1).fill(0n));
  A[0][0]=1n;
  for(let k=1;k<items.length;k++){
   const B=Array.from({length:vertices+1},()=>Array(pieces+1).fill(0n));
   for(let v=0;v<=vertices;v++)for(let p=0;p<=pieces;p++)
    for(let m=0;m*k<=v&&m<=p;m++)
     B[v][p]+=A[v-m*k][p-m]*choose(factor*items[k]+m-1,m);
   A=B;
  }
  return A;
 }
 for(let n=2;n<=6;n++)R.push(Number(ways(R,n-1,n-1,2)[n-1].reduce((a,b)=>a+b,0n)));
 const f={};
 for(let s=1;s<=4;s++){
  const inCount=ways(R,13-s,7)[13-s][7];
  const outCount=ways(R,s-1,s-1)[s-1].reduce((a,b)=>a+b,0n); // reserve one outward singleton.
  f[s]=[String(inCount),String(outCount),String(inCount*outCount)];
 }
 return {R,f,total:String(Object.values(f).reduce((a,b)=>a+BigInt(b[2]),0n))};
}


function independentSeven(){
 const edges=[];
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)edges.push([a,b]);
 const indeg=new Uint8Array(7),outdeg=new Uint8Array(7),D=new Int8Array(7);
 let regular=0,S2=0;
 function rec(i){
  if(i===edges.length){
   regular++;
   for(let x=0;x<7;x++)for(let y=x+1;y<7;y++)if(!(D[x]&D[y]))return;
   S2++;return;
  }
  const [a,b]=edges[i];
  for(const [p,q] of [[a,b],[b,a]]){
   if(outdeg[p]===3||indeg[q]===3)continue;
   outdeg[p]++;indeg[q]++;D[p]|=1<<q;
   rec(i+1);
   outdeg[p]--;indeg[q]--;D[p]^=1<<q;
  }
 }
 rec(0);
 return {regular,S2};
}
function independentTrees(){
 const types=[[],[{children:[],size:1}]];
 function enumerate(pool,n,left,out=[]){
  const result=[];
  function rec(i,rem,k){
   if(!rem){if(k===0)result.push(out.slice());return;}
   if(k<=0)return;
   for(let j=i;j<pool.length;j++){
    const t=pool[j];if(t.size*k>rem)break;
    out.push(t);rec(j,rem-t.size,k-1);out.pop();
   }
  }
  rec(0,n,left);return result;
 }
 for(let n=2;n<=6;n++){
  const pool=types.flatMap(A=>A.flatMap(t=>[-1,1].map(dir=>({...t,dir}))));
  types[n]=Array.from({length:n-1},(_,i)=>enumerate(pool,n-1,i+1)).flat().map(children=>({children,size:n}));
 }
 const pool=types.flat().filter(t=>t.size>0),singleton=pool[0];
 function flatten(root){
  const A=[];
  function rec(x){
   const j=A.length;A.push([]);
   for(const child of x.children){
    const k=rec(child);
    A[j].push([k,child.dir]);A[k].push([j,-child.dir]);
   }
   return j;
  }
  rec(root);return A;
 }
 function unrootedKey(A){
  function enc(v,p,d){return "("+A[v].filter(([w])=>w!==p).map(([w,e])=>(d*e===1?"+":"-")+enc(w,v,d)).sort().join("")+")";}
  return A.flatMap((_,i)=>[enc(i,-1,1),enc(i,-1,-1)]).sort()[0];
 }
 function pureFourStar(t){
  if(t.size!==4)return false;
  const A=flatten(t), center=A.find(B=>B.length===3);
  return !!center&&center.every(x=>x[1]===center[0][1]);
 }
 function nonAntidirectedFivePath(t){
  if(t.size!==5)return false;
  const A=flatten(t);
  return A.every(B=>B.length<=2)&&A.some(B=>B.length===2&&B[0][1]!==B[1][1]);
 }
 const known=new Set(),all=new Set(),counts=[],allCounts=[],splits=[];
 for(let s=1;s<=6;s++){
  const A=enumerate(pool,13-s,7),B=[];
  for(let k=0;k<=s-1;k++)B.push(...enumerate(pool,s-1,k));
  let selected=0,pure4Residual=0,otherResidual=0;
  for(const a of A)for(const b of B){
   const children=[...a.map(t=>({...t,dir:-1})),...[singleton,...b].map(t=>({...t,dir:1}))];
   const k=unrootedKey(flatten({children}));all.add(k);
   if(s<=4||b.every(t=>t.size<=3||(t.size===4&&!pureFourStar(t))||(s===6&&nonAntidirectedFivePath(t)))){known.add(k);selected++;}else if(b.some(pureFourStar))pure4Residual++;else otherResidual++;
  }
  counts.push(selected); splits.push([pure4Residual,otherResidual]);allCounts.push(A.length*B.length);
 }
 return {rooted:types.map(x=>x.length),counts,allCounts,unrootedModReversal:known.size,allWithDegreeSeven:all.size,residual:all.size-known.size,splits};
}

function expandedChecks(){
 const outcomes=[];
 for(let b=7;b<=11;b++){
  const m=26-b,E=5*b-b*(b-1)/2;
  const high=m-13, candidates=high-Number(b===7);
  const B=b-Math.floor(E/candidates);
  if(B<(b===7?5:6))throw Error('six-outside seat bound');
  let fallback=null;
  if(b<=9){
   const half=m-15, e=4*b-b*(b-1)/2;
   fallback=b-Math.floor(e/half);
   if(fallback<6)throw Error('five-outside seat bound');
  }
  outcomes.push({b,m,E,high,candidates,B,fallback});
 }
 return outcomes;
}

console.log(JSON.stringify({forests:checkForests(),seven:smallBench(),oriented:counts(),independent:independentSeven(),trees:independentTrees(),extended:expandedChecks()},null,2));

const A=independentTrees(), F=expandedChecks();
if(JSON.stringify(A.counts)!=='[1022,213,132,100,70,85]'||
   JSON.stringify(A.allCounts)!=='[1022,213,132,100,78,160]'||
   JSON.stringify(A.splits)!=='[[0,0],[0,0],[0,0],[0,0],[8,0],[4,71]]'||
   A.unrootedModReversal!==1622||A.allWithDegreeSeven!==1705)throw Error('scope mismatch');
const newSeats=F.map(({b,m,E})=>b-Math.floor(E/(m-14)));
if(newSeats+''!=='5,5,6,8,11'||14-9<3||14-5<8)throw Error('star seat mismatch');
console.log('Pure-star addendum: ' + JSON.stringify({newSeats,base:1622,withAllS5:1630,withFourStarS6:1634,remaining:71,splits:A.splits}));
