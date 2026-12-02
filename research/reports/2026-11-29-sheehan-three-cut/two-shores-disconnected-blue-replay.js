
const V=[...Array(15).keys()], x=0,u=1,v=2, W=[3,4,5,6,7,8,9], Z=[10,11,12,13,14];
const ed=(u,v)=>u<v?[u,v]:[v,u], path=p=>p.slice(1).map((a,i)=>ed(p[i],a)), ring=p=>path([...p,p[0]]), k=e=>e.join(",");
const H=[x,...Z,u,...W,v], F=[[W[1],W[3],W[5]],[x,W[2],W[0],W[6],W[4]],[Z[0],Z[2],Z[4]],[u,Z[1],Z[3],v]];
const E=ring(H).concat(...F.map(ring)), S=new Set(E.map(k));
if(S.size!==30||V.some(u=>E.filter(e=>e.includes(u)).length!==4))throw Error("degree");
function connected(V,rm){
 const C=new Set([V.find(x=>!rm.includes(x))]);
 for(let x of C)for(let e of E)if(e.includes(x)){let y=e.find(z=>z!==x);if(!rm.includes(y))C.add(y);}
 return C.size===V.length-rm.length;
}
let del=0;for(let a of V)for(let b of V)if(a<b){if(!connected(V,[a,b]))throw Error("not 3-connected");del++;}
const real=V.slice(0,10), dummy=ed(x,u), E0=E.filter(e=>e.every(v=>real.includes(v))), E1=E0.concat([dummy]);
const old=[x,u,...W,v].join();
function dfs(P){
 if(P.length===10){if(P.join()!==old&&E1.some(e=>k(e)===k(ed(P.at(-1),x))))return P;return null;}
 for(let a of real)if(!P.includes(a)&&E1.some(e=>k(e)===k(ed(P.at(-1),a)))){let r=dfs(P.concat(a));if(r)return r;}return null;
}
const red=dfs([x,u]);if(!red)throw Error("no reduction alternate");let Q=red.flatMap(a=>a===x?[x,...Z]:[a]);
if(Q.length!==15||new Set(Q).size!==15||!ring(Q).every(e=>S.has(k(e))))throw Error("bad lift");
console.log({F,H,red,alternate:Q,deletedPairs:del});
