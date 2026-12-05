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
let stats={samples:0,masks:0,intervals:0,subsetChecks:0,pathChecks:0,fail:[],found:[]};
const cases=[
[10,[[1,6,2,0,5],[7,9,4,8,3]]],[12,[[7,4,8,10,5],[9,1,6,0,2,11,3]]],[14,[[8,5,9,11,6],[13,2,7,3,1,10,0,12,4]]],[14,[[6,0,4,9,5,1,3],[7,11,13,8,2,10,12]]],[14,[[4,8,13],[10,1,11,0,12],[3,6,2,7,5,9]]],[16,[[14,9,1],[3,15,7,2,10,8,12,5,11],[4,13,6,0]]]];
for(const [n,F] of cases){const z=solve(n,F);stats.samples++;for(let k of ['masks','intervals','subsetChecks','pathChecks'])stats[k]+=z[k];(z.x?stats.found:stats.fail).push({n,F,result:z.x});}
console.log(JSON.stringify(stats));