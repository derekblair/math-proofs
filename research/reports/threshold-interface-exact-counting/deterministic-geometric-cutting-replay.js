"use strict";
function replay(){
 let seed=45839011;
 const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>12)%n;
 const range=(n,f)=>Array.from({length:n},(_,i)=>f(i));
 const stats={fixtures:0,nodes:0,prefixes:0,exactExpectations:0,rangesChecked:0,strictBoundaryChecks:0,parameterRegimes:0};
 function reduce(items,m,a){
   const supports=items.map(x=>x.x), mass=items.reduce((s,x)=>s+x.w,0n), M=BigInt(m);
   const cuts=[...new Set(supports.flatMap(x=>[2*x-1,2*x,2*x+1]))].sort((a,b)=>a-b);
   const rs=new Map();
   for(const lo of cuts)for(const hi of cuts)if(lo<hi){
     const mask=items.map(t=>lo<2*t.x&&2*t.x<hi);
     rs.set(mask.map(Number).join(""),mask);
   }
   rs.set("all",items.map(()=>true));rs.set("none",items.map(()=>false));
   const constraints=[...rs.values()].map(mask=>{
     const p=items.reduce((s,t,j)=>s+(mask[j]?t.w:0n),0n);
     const dp=[range(m+1,c=>(BigInt(c)*mass-M*p)**BigInt(2*a))];
     for(let l=1;l<=m;l++)dp.push(range(m-l+1,c=>(mass-p)*dp[l-1][c]+p*dp[l-1][c+1]));
     return {mask,p,dp,c:0};
   });
   let before=constraints.reduce((b,q)=>b+q.dp[m][0],0n);
   const initial=before;
   const chosen=[];
   for(let l=m;l>0;l--){
     const next=items.map((_,j)=>constraints.reduce((b,q)=>b+q.dp[l-1][q.c+Number(q.mask[j])],0n));
     if(next.reduce((tot,x,j)=>tot+x*items[j].w,0n)!==before)throw Error("conditional average");
     stats.exactExpectations++;
     const i=next.reduce((best,x,j)=>x<next[best]?j:best,0);
     if(next[i]*mass>before)throw Error("selected potential");
     for(const q of constraints)q.c+=Number(q.mask[i]);
     chosen.push(supports[i]);before=next[i];stats.prefixes++;
   }
   if(before*mass**M>initial)throw Error("final potential");
   for(const q of constraints){
     const diff=M*q.p-BigInt(q.c)*mass;
     if(diff**2n>(M*mass)**2n/4n)throw Error("local half-error");
     stats.rangesChecked++;
   }
   stats.nodes++;
   return chosen;
 }
 function summarize(xs,m,a){
   if(xs.length<=m)return xs;
   const mid=xs.length>>1;
   const nodes=[summarize(xs.slice(0,mid),m,a),summarize(xs.slice(mid),m,a)];
   const items=[...nodes[0].map(x=>({x,w:BigInt(mid*nodes[1].length)})),
                ...nodes[1].map(x=>({x,w:BigInt((xs.length-mid)*nodes[0].length)}))];
   return reduce(items,m,a);
 }
 for(let f=0;f<35;f++){
   const m=16+rnd(7);
   const xs=range(19+rnd(39),()=>rnd(17)-8);
   const picked=summarize(xs,m,6);
   const cuts=[...new Set(xs.flatMap(x=>[2*x-1,2*x,2*x+1]))];
   for(const lo of cuts)for(const hi of cuts)if(lo<hi){
     const exact=xs.filter(x=>lo<2*x&&2*x<hi).length;
     const observed=picked.filter(x=>lo<2*x&&2*x<hi).length;
     if(Math.abs(exact/xs.length-observed/picked.length)>0.5)throw Error("fixture global error");
     if(exact>xs.length/2&&observed===0)throw Error("heavy separator omitted");
     stats.strictBoundaryChecks++;
   }
   stats.fixtures++;
 }
 return stats;
}
function verifyScalarCutoff(){
 let checked=0;
 for(const D of [2,3,8,25,128,1024,2**20,2**32]){
  const ell=Math.ceil(Math.log2(16*(D+2)));
  for(const r of [1,7,128,2**26])for(const logu of [16,20,28,35]){
   const u=2**logu, ms=Math.ceil(160*(D+1)*u/2), t=Math.floor(u/(64*ell));
   if(t<1||u<128*ell)continue;
   const query=t*Math.log2(9*Math.E*ms/t);
   const box=t*(512*ell+1);
   const logHeight=5+512*ell+Math.log2(ms);
   const logU=Math.log2(2**20*(D+1)*u)+Math.max(512*ell,Math.log2(r+1));
   if(query>u/8||box<4*u||logHeight>logU-Math.log2(100))throw Error("uniform scalar bounds");
   checked++;
  }
 }
 return checked;
}
console.log(JSON.stringify({...replay(),parameterRegimes:verifyScalarCutoff()}));
