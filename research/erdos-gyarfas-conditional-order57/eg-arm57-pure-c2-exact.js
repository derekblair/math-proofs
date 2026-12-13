
const P=[];for(let i=4;i<10;i++)for(let j=i+1;j<10;j++)if(((i-4)>>1)!==((j-4)>>1))P.push([i,j]);
const perms=[];
for(let p=0;p<3;p++)for(let q=0;q<3;q++)if(p!==q)for(let sw=0;sw<8;sw++){
 const z=[p,q,3-p-q],f=i=>4+2*z[(i-4)>>1]+(((i-4)&1)^(sw>>((i-4)>>1)&1));
 perms.push({f, edge:P.map(([i,j])=>P.findIndex(([a,b])=>(a===f(i)&&b===f(j))||(b===f(i)&&a===f(j))))});
}
function arrays(m,n){let R=[];for(let i=0;i<3**m;i++){let a=[],j=i;for(let k=0;k<m;k++){a.push(j%3);j=Math.floor(j/3);}if(a.reduce((s,x)=>s+x,0)===n)R.push(a);}return R;}
const core=[[0,1],[0,2],[0,3],...[1,2,3].flatMap((v,i)=>[[v,4+2*i],[v,5+2*i]])];
function graph(n,E){const g=Array.from({length:n},()=>[]);for(let [u,v] of E){g[u].push(v);g[v].push(u);}return g;}
function safe(g,u,v,L){const Q=[u],seen=Array(g.length).fill(-1);seen[u]=0;for(const x of Q){if(seen[x]>=L)continue;for(const y of g[x])if(seen[y]<0){if(y===v)return false;seen[y]=seen[x]+1;Q.push(y);}}return true;}
function put(g,u,v){g[u].push(v);g[v].push(u);}
function pop(g,u,v){if(g[u].pop()!==v||g[v].pop()!==u)throw "pop";}
function orbit(md,ms){const key=md.reduce((a,b,i)=>a+b*3**i,0)*4096+ms;
 for(const {f,edge} of perms){let v=0,w=0;for(let i=0;i<6;i++)v+=md[i]*3**(f(i+4)-4);if(v*4096>key)continue;
 for(let j=0;j<12;j++)if(ms>>j&1)w|=1<<edge[j];if(v*4096+w<key)return false;}return true;
}
function seedRows(){
 let rows=[],sizes=[0,0,0];
 for(let r=0;r<=2;r++)for(const d of arrays(6,r))for(let ms=0;ms<4096;ms++){
 let degree=Array(6).fill(0),g=graph(14,core),ok=true;
 for(let j=0;j<12;j++)if(ms>>j&1){const [a,b]=P[j];if(++degree[a-4]+d[a-4]>2||++degree[b-4]+d[b-4]>2||!safe(g,a,b,3)){ok=false;break;}put(g,a,b);}
 if(!ok||!orbit(d,ms))continue;
 for(const ext of r===2?[[0,0,0,0]]:r===1?[[1,0,0,0]]:[[2,0,0,0],[1,1,0,0]]){
 rows.push({r,d,ms,ext});sizes[r]++;}
 }
 return {rows,sizes};
}

let witness=null,capped=false,start=Date.now(),cap=400000, limit=8000;
let stats={seeds:0,hNodes:0,hLeaves:0,baseQ:0,pNodes:0,checks:0,branches:[]};
function stop(){return stats.hNodes+stats.pNodes>=cap||((stats.hNodes+stats.pNodes)%256===0&&Date.now()-start>limit);}
function complete(seed){
 const {d,ms,ext}=seed,dist=[0,0,0,0,...d,...ext],target=dist.map(z=>3-z),a=graph(14,core);
 for(let j=0;j<12;j++)if(ms>>j&1)put(a,...P[j]);
 function leaf(){
  stats.hLeaves++;
  const E=[];for(let i=0;i<14;i++)for(const j of a[i])if(i<j)E.push([i,j]);
  if(E.length!==20)throw "H edge count";
  const B=Array.from({length:48},()=>[]),q=[];
  for(let e=0;e<20;e++)for(const x of E[e]){put(B,x,14+e);q.push([x,14+e]);}
  let k=34;for(let i=0;i<14;i++)for(let z=0;z<dist[i];z++){put(B,i,k);q.push([i,k++]);}
  if(k!==36)throw "leaves";
  let rem=Array.from({length:22},(_,i)=>i<20?1:2), init=rem.map((_,i)=>rem.map((__,j)=>j).filter(j=>i!==j&&safe(B,14+i,14+j,6)));
  if(init.some((x,i)=>x.length<rem[i]))return false;
  stats.baseQ++;
  function go(z){
   stats.pNodes++;if(stop()){capped=true;return true;}
   if(z===48){if(rem.some(x=>x))throw rem;witness={seed,E,residual:q.slice()};return true;}
   let at=-1,m=999,opts=null;
   for(let i=0;i<22;i++)if(rem[i]){
    const row=init[i].filter(j=>{if(!rem[j])return false;stats.checks++;return safe(B,14+i,14+j,6);});
    if(row.length<rem[i])return false;
    if(row.length<m){at=i;m=row.length;opts=row;}
   }
   if(at<0)throw "pair step";
   for(const j of opts){
    rem[at]--;rem[j]--;put(B,14+at,z);put(B,z,14+j);q.push([z,14+at],[z,14+j]);
    if(go(z+1))return true;
    q.pop();q.pop();pop(B,z,14+j);pop(B,14+at,z);rem[at]++;rem[j]++;
   }
   return false;
  }
  return go(36);
 }
 function search(){
  stats.hNodes++;if(stop()){capped=true;return true;}
  let best=9999,u=-1,opts=null,need=0;
  for(let i=4;i<14;i++)if(a[i].length<target[i]){
   const k=target[i]-a[i].length,c=[];
   for(let j=4;j<14;j++)if(j!==i&&(i>=10||j>=10)&&a[j].length<target[j]&&safe(a,i,j,3))c.push(j);
   const l=c.length;if(l<k)return false;
   const n=k===1?l:k===2?l*(l-1)/2:l*(l-1)*(l-2)/6;
   if(n<best){u=i;opts=c;best=n;need=k;}
  }
  if(u<0)return leaf();
  function row(i,k){
   if(k===0)return search();
   for(let j=i;j<=opts.length-k;j++){
    const v=opts[j];
    if(v>=10&&!a[v].length){
     let hold=false;for(let w=10;w<v;w++)if(w!==u&&!a[w].length&&target[w]===target[v]){hold=true;break;}
     if(hold)continue;
    }
    if(!safe(a,u,v,3))continue;
    put(a,u,v);if(row(j+1,k-1))return true;pop(a,u,v);
   }
   return false;
  }
  return row(0,need);
 }
 return search();
}
function main(lo,hi,millis=40000){
 const {rows,sizes}=seedRows();
 start=Date.now(); limit=millis;
 for(let k=lo;k<Math.min(hi,rows.length);k++){
  const prev=[stats.hNodes,stats.hLeaves,stats.baseQ,stats.pNodes,stats.checks];
  stats.seeds++;let found=complete(rows[k]);
  const now=[stats.hNodes,stats.hLeaves,stats.baseQ,stats.pNodes,stats.checks];
  stats.branches.push([k,...now.map((n,j)=>n-prev[j])]);
  if(found)break;
 }
 printResult({lo,hi,stats,sizes,ms:Date.now()-start,capped,witness});
}

const expected=[[0,12,12,1478,215,8,16,547],[12,24,12,1293,262,57,120,4482],[24,36,12,1099,121,5,10,341],[36,48,12,1451,242,20,44,1723],[48,60,12,1073,183,24,49,1716],[60,72,12,294,26,0,0,0],[72,84,12,481,46,8,16,432],[84,96,12,522,40,0,0,0],[96,108,12,409,35,0,0,0],[108,120,12,226,6,1,2,55],[120,132,12,278,34,9,18,516],[132,139,7,59,0,0,0,0]];
const lo=Number(process.argv[2]);
const rec=expected.find(r=>r[0]===lo);
if(!rec)throw Error("Usage: node FILE firstSeedIndex (12-step shard starts)");
function printResult(r){
 console.log(JSON.stringify(r));
 if(r.capped||r.witness){process.exitCode=2;return;}
 if(JSON.stringify(Object.values(r.stats).slice(0,6))!==JSON.stringify(rec.slice(2)))throw Error("receipt mismatch");
}
main(lo,rec[1]);
