const assert=(p,m)=>{if(!p)throw Error(m)};
function solve(n,F){
 const blue=Array(n).fill(0).map(()=>[]);for(const c of F)for(let i=0;i<c.length;i++){const u=c[i],v=c[(i+1)%c.length];blue[u].push(v);blue[v].push(u);}
 let masks=0,intervals=0,subsetChecks=0,pathChecks=0;
 const cache=new Map;
 function gap(v,A){
  const L=v.length,idx=new Map(v.map((x,i)=>[x,i])),internal=[],bnd=Array.from({length:L},(_,i)=>blue[v[i]].some(w=>A>>w&1));
  for(let i=0;i<L;i++)for(let w of blue[v[i]])if(idx.has(w)&&idx.get(w)>i)internal.push([i,idx.get(w)]);
  const key=JSON.stringify([v,internal,bnd]);if(cache.has(key))return cache.get(key);
  intervals++;
  for(let m=0;m<2**internal.length;m++){
   subsetChecks++;const g=Array.from({length:L},(_,i)=>(i>0?1<<(i-1):0)|(i+1<L?1<<(i+1):0)),d=new Int8Array(L);
   internal.forEach(([a,b],j)=>{if(m>>j&1){g[a]|=1<<b;g[b]|=1<<a;d[a]++;d[b]++;}});
   const E=new Int32Array(L).fill(-1),all=(1<<L)-1;
   function ends(s){
    if(E[s]>=0)return E[s];let e=0;
    function rec(v,seen){pathChecks++;if(seen===all){e|=1<<v;return;}let a=g[v]&~seen;while(a){const bit=a&-a;a^=bit;rec(31-Math.clz32(bit),seen|bit);}}
    rec(s,1<<s);E[s]=e;return e;
   }
   let req=(1|(1<<(L-1))),done=0,attach=0,valid=true;
   while(req&~done){let bit=(req&~done)&-(req&~done),i=31-Math.clz32(bit);done|=bit;let e=ends(i);while(e){const bit2=e&-e;e^=bit2;let j=31-Math.clz32(bit2);if(!(d[j]&1)){if(!bnd[j]){valid=false;break;}attach|=bit2;req|=bit2;}}if(!valid)break;}
   if(valid){const chosen={v,internal:internal.filter((_,j)=>m>>j&1),attach:v.filter((_,j)=>attach>>j&1)};cache.set(key,chosen);return chosen;}
  }
  cache.set(key,null);return null;
 }
 function feasible(A){
  let s=31-Math.clz32(A),g=[],ans=[];
  for(let z=1;z<=n;z++){let i=(s+z)%n;if(A>>i&1){assert(g.length>0,'nonempty');const q=gap(g,A);if(!q)return null;ans.push(q);g=[];}else g.push(i);}
  return ans;
 }
 function en(i,A,prev){
  if(i===n){if(A&&!(prev&&(A&1))){masks++;const q=feasible(A);if(q)return {A,q};}return null;}
  // Prefer large marker sets; gaps smaller.
  return (!prev?en(i+1,A|(1<<i),true):null)||en(i+1,A,false);
 }
 let x=en(0,0,false);return{x,masks,intervals,subsetChecks,pathChecks};
}
let seed=813697;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
function gen(n,parts){
 for(let tr=0;tr<10000;tr++){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}let F=[],k=0;for(let p of parts){F.push(a.slice(k,k+p));k+=p;}
 if(F.every(c=>c.every((x,i)=>{let d=Math.abs(x-c[(i+1)%c.length]);return d!==1&&d!==n-1;})))return F;
 }return null;
}
function verify(n,F,cert){
 const A=cert.A,adj=Array.from({length:n},(_,i)=>new Set([(i+n-1)%n,(i+1)%n])),blue=Array.from({length:n},()=>[]);
 for(const c of F)for(let j=0;j<c.length;j++){const v=c[j],w=c[(j+1)%c.length];blue[v].push(w);blue[w].push(v);}
 function add(u,v){assert(blue[u].includes(v),'actual chord');adj[u].add(v);adj[v].add(u);}
 for(const q of cert.q){for(const [i,j] of q.internal)add(q.v[i],q.v[j]);for(const u of q.attach){const v=blue[u].find(v=>A>>v&1);assert(v!==undefined,'attachment');add(u,v);}}
 const root=31-Math.clz32(A),first=(root+1)%n,all=(1<<n)-1;let H=0,P=0;
 function dfs(v,seen){if(seen===all){P++;assert(adj[v].size%2===1,'odd endpoint');if(adj[v].has(root))H++;return;}for(const w of adj[v])if(!(seen>>w&1))dfs(w,seen|1<<w);}
 dfs(first,1<<root|1<<first);
 assert(H>=2&&H%2===0,'alternate parity');return [H,P];
}
const stats={samples:0,masks:0,intervals:0,subsetChecks:0,pathChecks:0,fail:[],counts:[],weakFail:null};
const cases=[];
for(let n=8;n<=14;n+=2)for(let a=3;a<=n/2;a+=2)for(let k=0;k<6;k++){let F=gen(n,[a,n-a]);if(F)cases.push([n,F]);}
for(let n=12;n<=16;n+=2)for(let k=0;k<3;k++){let F=gen(n,[3,5,n-8]);if(F)cases.push([n,F]);}
for(let m=2;m<=3;m++){let n=5*m,F=[Array.from({length:m},(_,i)=>[5*i,5*i+2,5*i+4,5*i+1,5*i+3]).flat()];cases.push([n,F]);}
for(const [n,F] of cases){const z=solve(n,F);stats.samples++;for(const k of ['masks','intervals','subsetChecks','pathChecks'])stats[k]+=z[k];if(!z.x){stats.fail.push({n,F,masks:z.masks});if(stats.fail.length>=2)break;}else{const [H,P]=verify(n,F,z.x);stats.counts.push([n,H,P]);if(n===10&&F.length===1)stats.weakFail={F,cert:z.x,H,P};}}
console.log(JSON.stringify(stats));