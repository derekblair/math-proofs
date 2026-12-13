'use strict';
const assert=x=>{if(!x)throw Error('control')};
const n=4,N=1<<n,E=[];for(let v=0;v<N;v++)for(let j=0;j<n;j++)if(!(v>>j&1))E.push([v,v^(1<<j),j]);const ix=(a,b)=>E.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
const pc=x=>x.toString(2).replace(/0/g,'').length;
const Q=[];for(let a=0;a<N;a++)for(let i=0;i<n;i++)if(!(a>>i&1))for(let j=i+1;j<n;j++)if(!(a>>j&1)){
const b=a^(1<<i),c=a^(1<<j),d=b^(1<<j);const ii=[ix(a,b),ix(a,c),ix(b,d),ix(c,d)];const sides=pc(a)%2===0?[[a,d],[b,c]]:[[b,c],[a,d]];const pts=pc(a)%2===0?[[0,2],[0,1]]:[[0,1],[0,2]];Q.push({ii,sides,pts});}
function sat(pairs){const adj=Array.from({length:N},()=>[]);for(const [a,b,p] of pairs){adj[a].push([b,p]);adj[b].push([a,p]);}const z=Array(N).fill(-1);for(let a=0;a<N;a++)if(z[a]<0){z[a]=0;const q=[a];for(const u of q)for(const [v,p] of adj[u]){const w=z[u]^p;if(z[v]<0){z[v]=w;q.push(v);}else if(z[v]!==w)return false;}}return true;}
const log=[];
for(const R of [new Set([0,3,10]),new Set([0,2,6,8,19])]){
  // Edge bit 0 denotes a positive (retained) sign.
  const base=E.map(([v,w,j],i)=>(pc(v&((1<<j)-1))%2)^(R.has(i)?1:0));
  const defect=Q.filter(({ii})=>ii.reduce((s,i)=>s^base[i],0)===0), patterns=new Map();
  for(let s=0;s<(1<<(N-1));s++){
    const h=E.map(([u,v],i)=>base[i]^((s<<1)>>u&1)^((s<<1)>>v&1));
    const key=defect.flatMap(({ii,pts})=>pts.map(([a,b])=>h[ii[a]]^h[ii[b]])).join('');
    const passes=Q.every(({ii})=>ii.some(i=>h[i]===1));
    patterns.set(key,passes||patterns.get(key)||false);
  }
  let valid=0;for(const [key,ground] of patterns){const eq=[];let j=0;
    for(const {ii,pts,sides} of defect){const z=[+key[j++],+key[j++]];for(let p=0;p<2;p++){const [u,v]=sides[p],[a,b]=pts[p];eq.push([u,v,z[p]^base[ii[a]]^base[ii[b]]]);}if(z[0]===0&&z[1]===0)for(const i of ii){const [u,v]=E[i];eq.push([u,v,1^base[i]]);}}
    const x=sat(eq);assert(x===ground);if(x)valid++;
  }
  log.push({defects:defect.length,patterns:patterns.size,valid});
}
const C=[...Array(128).keys()].sort((a,b)=>pc(a)-pc(b)||(a===b?0:((a&(a^b)&-(a^b))?-1:1)));const S=new Set();let b39,b40;
for(let i=0;i<40;i++){const x=C[i];S.add(x);for(let j=0;j<7;j++)S.add(x^(1<<j));if(i===38)b39=S.size;if(i===39)b40=S.size;}
assert(b39===82&&b40===83);
console.log(JSON.stringify({log,b39,b40}));
