'use strict';
const assert = require('node:assert/strict');
const frontier = function(n,k,forced){
 const eu=[],adj=Array.from({length:n},()=>[]),m=((a,b)=>{while(b)[a,b]=[b,a%b];return a;})(n,k);
 for(const h of [1,k])for(let a=0;a<n;a++){
  const b=(a+h)%n,L=Math.min(a,b),U=Math.max(a,b),e=eu.length,mask=h===k?1<<(a%m):0;
  eu.push([L,U,mask]);adj[L].push([U,e]);adj[U].push([L,e]);
 }
 const newest=adj.map(z=>Math.max(...z.map(x=>x[0])));
 let active=[],tab=new Map([["|0",1n]]),max=0,done=Array(1<<m).fill(0n);
 for(let j=0;j<n;j++){
  const ij=active.concat(j),pos=new Map(ij.map((a,b)=>[a,b]));
  const prev=adj[j].filter(x=>x[0]<j).map(([a,e])=>[pos.get(a),e]);if(prev.some(x=>x[0]===undefined))throw Error("frontier");
  const rem=ij.map(a=>newest[a]>j),next=new Map();
  for(const [z,count] of tab){
   const [u,v]=z.split("|"),state=u.split(",").filter(Boolean).map(Number),M0=Number(v);
   for(let s=0;s<(1<<prev.length);s++){
    let ok=true,M=M0,closed=false;
    const deg=state.map(x=>x%3).concat(0),cl=state.map(x=>Math.floor(x/3)).concat(0),q=ij.length-1;
    for(let l=0;l<prev.length&&ok;l++){
     const [p,e]=prev[l],yes=Boolean(s&(1<<l));if(!yes){if(e===forced)ok=false;continue;}
     if(++deg[p]>2||++deg[q]>2){ok=false;break;}M|=eu[e][2];
     const a=cl[p],b=cl[q];
     if(closed){ok=false;break;}
     if(a&&a===b){if(j!==n-1){ok=false;break;}closed=true;}
     else if(a&&b){for(let t=0;t<cl.length;t++)if(cl[t]===a)cl[t]=b;}
     else if(a||b){cl[p]=cl[q]=a||b;}
     else {cl[p]=cl[q]=q+3;}
    }
    if(!ok||rem.some((r,t)=>!r&&deg[t]!==2))continue;
    if(j===n-1){if(closed)done[M]+=count;continue;}
    if(closed)continue;
    let z="", c=0;const map=new Map();
    for(let t=0;t<cl.length;t++)if(rem[t]){
     const a=cl[t];if(!map.has(a)&&a>0)map.set(a,++c);
     z+=((map.get(a)||0)*3+deg[t])+",";
    }
    z+="|"+M;next.set(z,(next.get(z)||0n)+count);
   }
  }
  active=ij.filter((_,i)=>rem[i]);tab=next;max=Math.max(max,tab.size);
 }
 return {max,done:done.map(String)};
};

function fib(n){let a=0n,b=1n;while(n--)[a,b]=[b,a+b];return a;}
for(const [n,full] of [[16,"560"],[32,"258832"],[64,"39300566352"],[128,"1374446072824268403536"]]){
 const z=frontier(n,4,-1),b=frontier(n,4,n),L=n/4;
 const a=String(fib(L-1)+fib(L+1)-1n),r=String(fib(L-1));
 assert.equal(z.done[0],"1");assert.equal(b.done[0],"0");assert.equal(z.done[15],full);
 for(const s of [3,6,9,12])assert.equal(z.done[s],a);
 for(const s of [3,9])assert.equal(b.done[s],r);
 for(const s of [6,12])assert.equal(b.done[s],"0");
 assert(z.done.slice(1).every(x=>BigInt(x)%2n===0n));
 assert.equal(b.done.map(BigInt).reduce((x,y)=>x+y,0n)%2n,0n);
 if(n===16){assert.equal(z.done[7],"16");assert.equal(b.done[7],"5");}
 console.log({n,full,adjacentPair:a,adjacentPairWithMark:r,states:z.max});
}
