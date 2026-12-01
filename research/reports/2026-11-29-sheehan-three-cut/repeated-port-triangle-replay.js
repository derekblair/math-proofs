/* Literal independent verification of the six-port replacement and odd partition. */
const ring=p=>p.map((v,i)=>[v,p[(i+1)%p.length]]);
const key=([a,b])=>Math.min(a,b)+":"+Math.max(a,b);
function cycles(n,E){
 const A=Array.from({length:n},()=>[]);for(let i=0;i<E.length;i++){const [a,b]=E[i];A[a].push([b,i]);A[b].push([a,i]);}
 const val=new Set();function go(x,M,V){if(V===(1<<n)-1){for(const[v,i]of A[x])if(!v)val.add(M|(1<<i));return}
 for(const [v,i]of A[x])if(!(V>>v&1))go(v,M|(1<<i),V|(1<<v));
 }go(0,0,1);return val;
}
const L=[[0,1],[1,2],[0,2]];
const R=["12","03","13","04","24","34","05","15","25"].map(x=>x.split("").map(y=>3+Number(y)));
const port=[0,1,0,1,2,2],cut=port.map((p,i)=>[p,3+i]);
const E=[...L,...R,...cut],h=cycles(9,E),full=(1<<E.length)-1;
const exact=[...h].filter(M=>(M>>12)===3&&h.has(full^M));
const vertices=Array.from({length:9},(_,i)=>i),deg=vertices.map(x=>E.filter(e=>e.includes(x)).length);
if(exact.length!==1||new Set(E.map(key)).size!==18||deg.some(x=>x!==4))throw Error("repeated ports");
console.log(JSON.stringify({hamiltonCycles:h.size,exactSplitDecompositions:exact.length,distinguishedEdges:E.filter((_,i)=>exact[0]>>i&1)}));
function* pm(xs){
 if(xs.length===0){yield [];return;}const [a,...t]=xs;
 for(let i=0;i<t.length;i++)for(const r of pm(t.filter((_,j)=>j!==i)))yield [[a,t[i]],...r];
}
const matchings=[...pm([0,1,2,3,4,5])],R0=R.map(e=>e.map(x=>x-3));
const pattern=matchings.map(A=>{
 const B=[...R0,...A],c=cycles(6,B),q=(1<<B.length)-1;return [...c].filter(x=>(x>>9)===0&&c.has(q^x)).length&1;
});
let checks=0,odd=0;for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)if(port[i]!==port[j]){
 const k=matchings.findIndex(A=>A.some(e=>e[0]===i&&e[1]===j)&&A.some(([a,b])=>port[a]===port[b]));
 if(k<0)throw Error("expected split");const e=(1<<i)|(1<<j);
 const c=[...h].filter(M=>(M>>12)===e&&h.has(full^M)).length;
 if((c&1)!==pattern[k])throw Error("triangle signature");checks++;odd+=c&1;
}
const joined=matchings.filter(A=>A.every(([i,j])=>port[i]!==port[j]));
const seen=new Set([0]);
while(true){let n=seen.size;for(let i of [...seen])for(let j=0;j<joined.length;j++)if(joined[i].some(e=>joined[j].some(f=>key(e)===key(f))))seen.add(j);
 if(n===seen.size)break;
}
if(joined.length!==8||seen.size!==8||odd===0||checks!==12)throw Error("cube connectivity or odd partition");
console.log(JSON.stringify({trianglePairs:checks,odd,rightPattern:pattern,joinedComponent:seen.size}));