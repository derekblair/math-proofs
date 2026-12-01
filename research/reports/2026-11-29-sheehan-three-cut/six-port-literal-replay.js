/* Literal independent verification of the six-port replacement and odd partition. */
const ring=p=>p.map((v,i)=>[v,p[(i+1)%p.length]]);
const key=([a,b])=>Math.min(a,b)+":"+Math.max(a,b);
function cycles(n,E){
 const A=Array.from({length:n},()=>[]);for(let i=0;i<E.length;i++){const [a,b]=E[i];A[a].push([b,i]);A[b].push([a,i]);}
 const val=new Set();function go(x,M,V){if(V===(1<<n)-1){for(const[v,i]of A[x])if(!v)val.add(M|(1<<i));return}
 for(const [v,i]of A[x])if(!(V>>v&1))go(v,M|(1<<i),V|(1<<v));
 }go(0,0,1);return val;
}
const blue=[[2,6,0,8,4,12,14],[10,16,18],[5,1,9,3,7,11,15,17,19,13]].flatMap(ring);
const red=ring(Array.from({length:20},(_,i)=>i));
const G=new Set([...red,...blue].map(key));
const K=[...red,...blue].filter(([a,b])=>a<10&&b<10);
if(G.size!==40||K.length!==17||cycles(10,K).size)throw Error("local hypotheses");
const X=new Set([1,3,6,8]),r=K.filter(([a,b])=>!X.has(a)&&!X.has(b));
if(r.length!==1||key(r[0])!=="4:5")throw Error("separator");
const H=[0,1,2,6,5,4,8,7,3,9,10,11,12,13,14,15,16,17,18,19],C=new Set(ring(H).map(key));
if(H.length!==new Set(H).size||[...C].some(x=>!G.has(x))||red.slice(9).some(e=>!C.has(key(e))))throw Error("protected replacement");
const P=[[[2,4],[5,7]],[[2,7],[4,5]],[[2,5],[4,7]]];
const singleton=P.map(t=>{
 const E=[...K,[0,9],...t],r=cycles(10,E),all=(1<<E.length)-1;
 return [...r].filter(M=>(M>>K.length)===1&&r.has(all^M)).length;
});
const x=singleton.map(y=>singleton.reduce((a,b)=>a+b,0)/2-y);
if(String(x)!=="6,4,6")throw Error("path pairing counts "+[singleton,x]);
const L=["12","03","23","04","14","34","05","15","25"].map(x=>x.split("").map(Number));
const R=["12","03","13","04","24","34","05","15","25"].map(x=>x.split("").map(y=>6+Number(y)));
const Q=[...L,...R,...Array.from({length:6},(_,i)=>[i,6+i])],h=cycles(12,Q),m=(1<<Q.length)-1;
const exact=[...h].filter(M=>(M>>18)===3&&h.has(m^M)).length;
if(exact!==3)throw Error("odd exact partition");
for(let a=18;a<=1000;a+=4)if(144*a*a>=(a-1)**2*(a-2)**2)throw Error("union bound");
console.log(JSON.stringify({localCycles:0,protectedOutsideEdges:red.slice(9).length,pathPairingCounts:x,singleton,exactSixCutDecompositions:exact}));