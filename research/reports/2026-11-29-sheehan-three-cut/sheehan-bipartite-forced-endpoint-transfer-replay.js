"use strict";
const R=[0,3,4,5,2,7,6,1],B=[2,1,4,7,0,5,6,3],marks=[[4,5],[1,6]],ports=[0,1,2,3],V=[0,1,2,3,4,5,6,7];
const e=(a,b)=>Math.min(a,b)*8+Math.max(a,b), es=P=>P.slice(1).map((u,i)=>e(u,P[i]));
const RS=new Set(es(R)),MS=new Set(marks.map(([a,b])=>e(a,b))),E=new Set([...RS,...es(B)]),C=new Set([4,6]);
const H=new Set([...E].filter(x=>RS.has(x)||!C.has(x>>3)&&!C.has(x%8)));
const adj=(H,v)=>V.filter(u=>H.has(e(u,v))),deg=v=>adj(H,v).length,T=[1,3,5,7],D=T.filter(v=>v!==1&&deg(v)===2);
if(JSON.stringify(D)!=='[3]'||deg(1)!==2)throw Error('pruned degrees');
for(const v of T){const off=adj(H,v).find(u=>!RS.has(e(u,v)));
  if(v===1?(deg(v)%2===1):(!D.includes(v)&&deg(v)%2===0)){if(off===undefined)throw Error('no off-P');H.delete(e(v,off));}}
let counts={};const paths=[];
function dfs(P,S){if(P.length===8){if(![...MS].every(x=>es(P).includes(x)))throw Error('unforced mark');paths.push(P);counts[P.at(-1)]=(counts[P.at(-1)]??0)+1;return;}for(const u of adj(H,P.at(-1)))if(!(S>>u&1))dfs([...P,u],S|1<<u);}
dfs([0],1);
for(const P of paths){const x=P.at(-1),nb=[];for(let i=0;i+2<P.length;i++)if(H.has(e(P[i],x)))nb.push([...P.slice(0,i+1),...P.slice(i+1).reverse()]);
 if(nb.length!==deg(x)-1||nb.some(Q=>!paths.some(U=>U.every((u,i)=>u===Q[i]))))throw Error('wrong rotation adjacency');}
if(JSON.stringify(counts)!=='{"1":1,"3":1,"7":1}')throw Error('wrong fixture counts');
console.log(JSON.stringify({D,counts,total:paths.length,paths}));
