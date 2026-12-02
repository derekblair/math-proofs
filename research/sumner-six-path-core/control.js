"use strict";
// Node.js. Exact windows at widths six and seven for six-internal-vertex path cores.
function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
function models(w){
 const p=[];for(let a=0;a<w;a++)for(let b=a+2;b<w;b++)p.push([a,b]);
 const tests=[],cnt=1<<w,best=new Uint8Array(cnt),n=w*(w-1)/2;
 const base=Array.from({length:w},(_,i)=>(cnt-1)^( (1<<(i+1))-1));
 for(let word=0;word<1<<p.length;word++){
  const adj=base.slice();
  for(let k=0;k<p.length;k++)if(word>>k&1){const [a,b]=p[k];adj[a]^=1<<b;adj[b]|=1<<a;}
  for(let set=1;set<cnt;set++){
   let mx=0;
   for(let spare=set;spare;spare&=spare-1){
    const bit=spare&-spare,v=31-Math.clz32(bit),rem=set^bit;
    mx=Math.max(mx,best[rem]+pop(adj[v]&rem));
   }
   best[set]=mx;
  }
  if(best[cnt-1]===n-pop(word))tests.push(adj);
 }
 return tests;
}
function tuples(adj,edges){
 const w=adj.length;
 const I=Array.from({length:w},(_,i)=>i-2*pop(adj[i]&((1<<i)-1)));
 const O=Array.from({length:w},(_,i)=>2*pop(adj[i]>>>(i+1))-(w-i-1));
 const masks=new Set(),out=[];
 const E=Array.from({length:6},(_,i)=>edges.filter(([u,v])=>Math.max(u,v)===i));
 const p=[];
 function f(i,taken){
  if(i===6){
   const from=p.map(v=>I[v]),to=p.map(v=>O[v]);
   const mask=from.concat(to).reduce((a,b)=>8*a+b,0);
   if(!masks.has(mask)){masks.add(mask);out.push([from,to]);}
   return;
  }
  for(let j=0;j<w;j++){
   if(taken>>j&1)continue;
   p[i]=j;
   if(E[i].every(([u,v])=>(adj[p[u]]>>p[v])&1))f(i+1,taken|(1<<j));
  }
 }
 f(0,0);return out;
}
function demands(D){
 const req=new Int8Array(64);
 const order=[0,1,2,3,4,5].sort((i,j)=>D[j]-D[i]);
 for(let m=1;m<64;m++){
  let mx=-1,rem=pop(m);
  for(const i of order)if(m>>i&1){rem--;mx=Math.max(mx,D[i]-2*rem-1);}
  req[m]=mx;
 }
 return req;
}
const data={};for(const h of [6,7])data[h]=models(h);
function runOutside(shapes){
 const findings={};
 for(const [title,E,coreLeaf,codes] of shapes){
  const rs={};findings[title]=rs;
  for(const code of codes){
   const arcs=E.map(([u,v],i)=>code>>i&1?[u,v]:[v,u]);
   const m=[];for(let i=0;i<64;i++)for(let o=0;o<64;o++)if(i&&o&&pop(i)+pop(o)<6&&((i|o)&coreLeaf)===coreLeaf)m.push([i,o]);
   const hist={};let remaining=m;
   for(const h of [6,7]){
    const d=10-h, viable=new Map(remaining.map(([i,o])=>[(i<<6)|o,(1<<(d+3))-1]));
    for(const adj of data[h]){
     if(!viable.size)break;
     const choices=tuples(adj,arcs).map(([I,O])=>[demands(I),demands(O)]);
     for(const [k,bits] of viable){
      const i=k>>6,o=k&63;
      let got=0;
      for(const [L,R] of choices){
       for(let z=L[i];z<=d-R[o];z++)got|=1<<(z+1);
       if((got&bits)===bits)break;
      }
      if(got&bits)viable.set(k,got&bits);else viable.delete(k);
     }
    }
    hist[h]=viable.size;
    const done=new Set(viable.keys());
    remaining=remaining.filter(([i,o])=>!done.has((i<<6)|o));
   }
   rs[code]={hist,remaining};
  }
 }
 return {counts:Object.fromEntries(Object.entries(data).map(([k,v])=>[k,v.length])),findings};
}

function prep(adj,arcs,im,om){
 const w=adj.length, out=(u,v)=>Boolean(adj[u]>>v&1);
 const left=Array.from({length:w},(_,i)=>i-2*pop(adj[i]&((1<<i)-1)));
 const right=Array.from({length:w},(_,i)=>2*pop(adj[i]>>>(i+1))-(w-i-1));
 const E=Array.from({length:6},(_,i)=>arcs.filter(([u,v])=>Math.max(u,v)===i));
 const p=[], seen=new Set(), opts=[];
 function map(i,used){
  if(i===6){
   const x=p.map(v=>left[v]),y=p.map(v=>right[v]);
   const free=Array.from({length:w},(_,i)=>i).filter(j=>!(used>>j&1));
   const c=Array(12).fill(0);
   function add(k){
    if(k===free.length){
     const key=x.concat(y,c).join("");
     if(!seen.has(key)){seen.add(key);opts.push([x,y,c.slice()]);}
     return;
    }
    add(k+1);
    for(let j=0;j<6;j++){
     const d=out(free[k],p[j])?0:6;
     if(!((d?om:im)>>j&1))continue;
     c[d+j]++;add(k+1);c[d+j]--;
    }
   }
   add(0);return;
  }
  for(let j=0;j<w;j++)if(!(used>>j&1)){
   p[i]=j;
   if(E[i].every(([u,v])=>out(p[u],p[v])))map(i+1,used|(1<<j));
  }
 }
 map(0,0);return opts;
}
function req(x,delta){
 const J=[0,1,2,3,4,5].filter(i=>x[i]>0).sort((i,j)=>delta[j]-delta[i]);let d=0,m=0;
 for(const i of J){d+=x[i];m=Math.max(m,2*d+delta[i]-1);}
 return m;
}
function runInside(title,codes){
 const shape=defs.find(z=>z[0]===title), original=old.findings[title], stats={};
 for(const code of codes){
  const arcs=shape[1].map(([u,v],i)=>code>>i&1?[u,v]:[v,u]);
  const matches=[];
  for(const [im,om] of original[code].remaining){
   const c=Array.from({length:12},(_,i)=>((i<6?im:om)>>(i%6))&1);
   const cand=[];function go(i){if(i===12){cand.push(c.slice());return}if(!c[i])go(i+1);else for(let q=1;q<=3;q++){c[i]=q;go(i+1);}}
   go(0);
   let remain=cand;
   const results={};
   for(const w of [7]){
    const slack=10-w;
    const data=remain.map(x=>{
     const totalI=x.slice(0,6).reduce((s,t)=>s+t,0),totalO=x.slice(6).reduce((s,t)=>s+t,0);
     const base=2*(totalI+totalO)+slack, min=Math.max(0,2*totalI-2*(w-6)-1),max=Math.min(base,2*totalI+slack+2*(w-6)+1);
     return {base,min,max,bits:(1<<(max-min+1))-1,x};
    });
    let survivors=data;
    for(const adj of hs[w]){
     if(!survivors.length)break;
     const opts=prep(adj,arcs,im,om);
     survivors=survivors.filter(y=>{
      let mask=0;
      for(const [l,r,p] of opts){
       if(p.some((n,i)=>n>y.x[i]))continue;
       const rem=y.x.map((n,i)=>n-p[i]);
       const low=Math.max(y.min,req(rem.slice(0,6),l)),high=Math.min(y.max,y.base-req(rem.slice(6),r));
       for(let q=low;q<=high;q++)mask|=1<<(q-y.min);
       if((mask&y.bits)===y.bits)break;
      }
      y.bits&=mask;return y.bits!==0;
     });
    }
    const passed=new Set(survivors.map(q=>q.x));
    results[w]=passed.size;
    remain=remain.filter(x=>!passed.has(x));
    if(!remain.length)break;
   }
   matches.push({im,om,trial:cand.length,results,remain});
  }
  stats[code]=matches;
 }
 return stats;
}


const assert=require("node:assert/strict");
const defs=[["path6",[[0,1],[1,2],[2,3],[3,4],[4,5]],33,[1,2,3,4,5,6,9,10,14]]];
const old=runOutside(defs);
const hs=data;
assert.deepEqual(old.counts,{"6":108,"7":1343});
const supports={"1":[[2,33],[2,49],[3,32]],"3":[[4,33],[4,49]]};
for(const [code,item] of Object.entries(old.findings.path6))
 assert.deepEqual(item.remaining,supports[code]??[]);
const inner=runInside("path6",[1,3]);
assert.deepEqual(Object.fromEntries(Object.entries(inner).map(([c,x])=>[c,x.map(z=>z.remain.length)])),{"1":[4,18,4],"3":[18,54]});
console.log(JSON.stringify({supports,width6:Object.fromEntries(Object.entries(old.findings.path6).map(([c,r])=>[c,r.hist[6]])),width7:inner},null,2));
