"use strict";
// Node.js. Exact finite symbolic check for the five-vertex path core.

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
 const E=Array.from({length:5},(_,i)=>edges.filter(([u,v])=>Math.max(u,v)===i));
 const p=[];
 function f(i,taken){
  if(i===5){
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
 const req=new Int8Array(32);
 const order=[0,1,2,3,4].sort((i,j)=>D[j]-D[i]);
 for(let m=1;m<32;m++){
  let mx=-1,rem=pop(m);
  for(const i of order)if(m>>i&1){rem--;mx=Math.max(mx,D[i]-2*rem-1);}
  req[m]=mx;
 }
 return req;
}
const data={};for(const h of [5,6,7])data[h]=models(h);
function runOutside(shapes){
 const findings={};
 for(const [title,E,coreLeaf,codes] of shapes){
  const rs={};findings[title]=rs;
  for(const code of codes){
   const arcs=E.map(([u,v],i)=>code>>i&1?[u,v]:[v,u]);
   const m=[];for(let i=0;i<32;i++)for(let o=0;o<32;o++)if(((i|o)&coreLeaf)===coreLeaf)m.push([i,o]);
   const hist={};let remaining=m;
   for(const h of [5,6,7]){
    const d=8-h, viable=new Map(remaining.map(([i,o])=>[(i<<5)|o,(1<<(d+3))-1]));
    for(const adj of data[h]){
     if(!viable.size)break;
     const choices=tuples(adj,arcs).map(([I,O])=>[demands(I),demands(O)]);
     for(const [k,bits] of viable){
      const i=k>>5,o=k&31;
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
    remaining=remaining.filter(([i,o])=>!done.has((i<<5)|o));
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
 const E=Array.from({length:5},(_,i)=>arcs.filter(([u,v])=>Math.max(u,v)===i));
 const p=[], seen=new Set(), opts=[];
 function map(i,used){
  if(i===5){
   const x=p.map(v=>left[v]),y=p.map(v=>right[v]);
   const free=Array.from({length:w},(_,i)=>i).filter(j=>!(used>>j&1));
   const c=Array(10).fill(0);
   function add(k){
    if(k===free.length){
     const key=x.concat(y,c).join("");
     if(!seen.has(key)){seen.add(key);opts.push([x,y,c.slice()]);}
     return;
    }
    add(k+1);
    for(let j=0;j<5;j++){
     const d=out(free[k],p[j])?0:5;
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
 const J=[0,1,2,3,4].filter(i=>x[i]>0).sort((i,j)=>delta[j]-delta[i]);let d=0,m=0;
 for(const i of J){d+=x[i];m=Math.max(m,2*d+delta[i]-1);}
 return m;
}
function runInside(title,codes){
 const shape=defs.find(z=>z[0]===title), original=old.findings[title], stats={};
 for(const code of codes){
  const arcs=shape[1].map(([u,v],i)=>code>>i&1?[u,v]:[v,u]);
  const matches=[];
  for(const [im,om] of original[code].remaining){
   const c=Array.from({length:10},(_,i)=>((i<5?im:om)>>(i%5))&1);
   const cand=[];function go(i){if(i===10){cand.push(c.slice());return}if(!c[i])go(i+1);else for(let q=1;q<=3;q++){c[i]=q;go(i+1);}}
   go(0);
   let remain=cand;
   const results={};
   for(const w of [6,7]){
    const slack=8-w;
    const data=remain.map(x=>{
     const totalI=x.slice(0,5).reduce((s,t)=>s+t,0),totalO=x.slice(5).reduce((s,t)=>s+t,0);
     const base=2*(totalI+totalO)+slack, min=Math.max(0,2*totalI-2*(w-5)-1),max=Math.min(base,2*totalI+slack+2*(w-5)+1);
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
       const low=Math.max(y.min,req(rem.slice(0,5),l)),high=Math.min(y.max,y.base-req(rem.slice(5),r));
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
const defs=[["path",[[0,1],[1,2],[2,3],[3,4]],17,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]];
const old=runOutside(defs);
const hs=data;
assert.deepEqual(old.counts,{"5":17,"6":108,"7":1343});
const expectedOutside={1:[[2,17]],3:[[4,17]],7:[[8,17]],8:[[17,8]],12:[[17,4]],14:[[17,2]]};
for(let code=1;code<15;code++)assert.deepEqual(old.findings.path[code].remaining,expectedOutside[code]??[]);
const all=runInside("path",[1,3,7]);
const expectedInside={1:[23,3,1],3:[9,10,8],7:[23,3,1]};
for(const [code,items] of Object.entries(all)){
 const [x]=items;assert.equal(x.trial,27);assert.deepEqual([x.results[6],x.results[7],x.remain.length],expectedInside[code]);
}
assert.deepEqual(all[1][0].remain,[[0,3,0,0,0,1,0,0,0,3]]);
assert.deepEqual(all[7][0].remain,[[0,0,0,3,0,3,0,0,0,1]]);
const symmetric=[];
for(let x=1;x<=3;x++)for(let y=1;y<=3;y++)if(x+y>2)symmetric.push([0,0,3,0,0,x,0,0,0,y]);
assert.deepEqual(all[3][0].remain,symmetric);
console.log(JSON.stringify({models:old.counts, outside:Object.fromEntries(Object.entries(old.findings.path).map(([c,v])=>[c,[v.hist,v.remaining]])),inside:all},null,2));
