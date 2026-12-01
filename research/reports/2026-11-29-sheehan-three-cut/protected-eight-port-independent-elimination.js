/* Exact eight-port uniqueness contradiction: independent enumeration and elimination. */
const all=[0,1,2,3,4,5,6,7],groups=[[0,1,2],[3,4],[5,6,7]];
function* match(v){
 if(v.length===0){yield [];return;}
 const [a,...r]=v;for(let i=0;i<r.length;i++)for(const t of match(r.filter((_,j)=>i!==j)))yield [[a,r[i]],...t];
}
function* subset(a,k,i=0,p=[]){
 if(!k){yield p;return;}if(a.length-i<k)return;
 for(let j=i;j+k<=a.length;j++)yield* subset(a,k-1,j+1,[...p,a[j]]);
}
const bit=s=>s.reduce((m,i)=>m|(1<<i),0);
const ports=p=>p.flatMap(e=>e), ms=p=>bit(ports(p));
const norm=p=>p.map(([e,f])=>e<f?e+":"+f:f+":"+e).sort().join(",");
function connects(a,b){
 if(!a.length||!b.length||ms(a)!==ms(b))return false;
 const p=ports(a),found=new Set([p[0]]);
 for(let i=0;i<p.length;i++)for(const [x,y]of [...a,...b]){if(found.has(x))found.add(y);if(found.has(y))found.add(x);}
 return found.size===p.length;
}
const outside=Array.from({length:4},()=>[]);
for(const z of [1,3]){
 const seg=z===0?[[0],[1],[2]]:z===1?[[0,1],[2]]:z===2?[[0],[1,2]]:[[0,1,2]];
 let s=[[]];for(const g of seg){
  const comb=g.length===1?[...subset(groups[g[0]],2)]:
    groups[g[0]].flatMap(a=>groups[g.at(-1)].map(b=>[a,b]));
  s=s.flatMap(p=>comb.map(e=>[...p,e]));
 }outside[seg.length].push(...s);
}
const plant=[[[0,5]],[[1,2],[3,4],[6,7]]],key=st=>st.map(norm).join(";");
const allstates=[],states=[];
for(const k of [0,2,4])for(const v of subset(all,k)){
 if(k===4&&!v.includes(0))continue;
 const w=all.filter(t=>!v.includes(t));
 for(const a of match(v))for(const b of match(w)){
  const st=[a,b],isPlant=key(st)===key(plant),
        fits=[a,b].some(p=>(outside[p.length]??[]).some(c=>connects(p,c)));
  allstates.push(st);if(isPlant||!fits)states.push({a,b,isPlant});
 }
}
if(outside.map(x=>x.length).join()!=="0,9,18,0"||states.filter(p=>p.isPlant).length!==1)throw Error("states");
const active=states.filter(x=>!x.isPlant),A=[...match(all)];
const rows=[],rhs=[],names=[];
function add(v,b,name){rows.push(v);rhs.push(b);names.push(name)}
const marks=[null,...[...subset([0,1,2,3],2)]];
for(let t=0;t<A.length;t++)for(let j=1;j<marks.length;j++){
 const C=A[t],mark=marks[j];
 const participates=({a,b})=>{
  const u=ms(a),q=C.map(e=>Number((u>>e[0])&1));if(C.some((e,i)=>q[i]!==((u>>e[1])&1)))return false;
  if(mark&&q[mark[0]]!==q[mark[1]])return false;
  const x=C.filter((e,i)=>q[i]),y=C.filter((e,i)=>!q[i]);
  return ((!a.length&&x.length===0)||connects(a,x))&&connects(b,y);
 };
 const r=active.reduce((n,p,i)=>n|(participates(p)?1n<<BigInt(i):0n),0n);
 add(r,+participates(states.find(p=>p.isPlant)),[t,j]);
}
const G=new Map();let cert=0n;
for(let i=0;i<rows.length;i++){
 let r=rows[i],b=rhs[i],c=1n<<BigInt(i);
 while(r!==0n){
  const k=r&-r;if(!G.has(k)){G.set(k,[r,b,c]);break;}
  const [u,v,w]=G.get(k);r^=u;b^=v;c^=w;
 }
 if(r===0n&&b){cert=c;break;}
}
const used=names.filter((_,i)=>cert>>BigInt(i)&1n);
let check=0n,br=0;for(let i=0;i<rows.length;i++)if(cert>>BigInt(i)&1n){check^=rows[i];br^=rhs[i];}
if(!cert||check!==0n||br!==1)throw Error("no exact contradiction");
console.log(JSON.stringify({allStates:allstates.length,states:states.length,active:active.length,matchings:A.length,rows:rows.length,used,verified:br}));