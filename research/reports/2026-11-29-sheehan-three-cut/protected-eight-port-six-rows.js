"use strict";
const V=[0,1,2,3,4,5,6,7];
function M(S){return S.length?S.slice(1).flatMap(v=>M(S.filter(w=>w!==S[0]&&w!==v)).map(T=>[[S[0],v],...T])):[[]];}
function conn(P,Q) {
 if(P.length!==Q.length)return false;
 if(!P.length)return true;
 if(P.flat().some(v=>!Q.flat().includes(v)))return false;
 const seen=new Set(P[0]);
 for(let v of seen)for(let e of P.concat(Q))if(e.includes(v))seen.add(e[0]===v?e[1]:e[0]);
 return seen.size===2*P.length;
}
const groups=[[0,1,2],[3,4],[5,6,7]];
const two=S=>S.flatMap((u,i)=>S.slice(i+1).map(v=>[u,v]));
const O=[[], groups[0].flatMap(u=>groups[2].map(v=>[[u,v]])), [], []];
for(let a of two(groups[0]))for(let u of groups[1])for(let v of groups[2])O[2].push([a,[u,v]]);
for(let a of two(groups[2]))for(let u of groups[0])for(let v of groups[1])O[2].push([[u,v],a]);
for(let a of two(groups[0]))for(let b of two(groups[2]))O[3].push([a,[3,4],b]);
O[2]=O[2].filter(T=>T.some(([u,v])=>u<3&&(v===3||v===4))); O[3]=[];
const splices=P=>O[P.length]?.some(Q=>conn(P,Q));
const rows=[
 [[[0,3],[1,5],[2,7],[4,6]],0,2],
 [[[0,3],[1,6],[2,7],[4,5]],0,2],
 [[[0,5],[1,7],[2,3],[4,6]],1,2],
 [[[0,6],[1,7],[2,3],[4,5]],1,2],
 [[[0,7],[1,3],[2,5],[4,6]],0,1],
 [[[0,7],[1,3],[2,6],[4,5]],0,1]
];
const test=(P,Q, [C,i,j])=>{
 const S=P.flat(), bits=C.map(e=>e.every(v=>S.includes(v)));
 const L=C.filter((_,k)=>bits[k]), R=C.filter((_,k)=>!bits[k]);
 return bits[i]===bits[j] && conn(P,L) && conn(Q,R);
};
const count=[0,0,0]; let total=0;
for(let mask=0;mask<256;mask++){
 const S=V.filter(i=>mask>>i&1), T=V.filter(i=>!(mask>>i&1));
 if(S.length%2||S.length>4||S.length===4&&!(mask&1))continue;
 for(let P of M(S))for(let Q of M(T)){
   total++;
   const c=rows.reduce((a,r)=>a^Number(test(P,Q,r)),0);
   if(c){if(!splices(P)&&!splices(Q))throw Error("nonspliceable");
    count[P.length]++;}
 }
}
const planted=rows.reduce((a,r)=>a^Number(test([[0,5]],[[1,2],[3,4],[6,7]],r)),0);
if(total!==840||count.join()!=="0,48,12"||planted!==1)throw Error("certificate");
console.log({total,count,planted});
