"use strict";
const A=require("node:assert/strict");
const R=n=>Array.from({length:n},(_,i)=>i),pop=n=>n.toString(2).replaceAll("0","").length;
const w0=[0,3,4,0,2,3,6,2,5,0,1,2,4,6,1,4,5,1,3,5,6];
function compute(w,mark,full=false){
 const n=w.length,m=n/3,N=n+m,L=3**m;
 const E=w.flatMap((c,i)=>[[i,(i+1)%n],[i,n+c]]);
 const Adj=R(N).map(()=>[]),slot=[],pos=R(m).map(()=>[]),eid=new Map;
 const key=(u,v)=>u<v?u+":"+v:v+":"+u;
 E.forEach(([u,v],i)=>{Adj[u].push(v);Adj[v].push(u);eid.set(key(u,v),i);});
 w.forEach((c,i)=>{slot[i]=pos[c].length;pos[c].push(i);});
 const dim=full?L*E.length:L;
 const fullCube=(1n<<BigInt(L))-1n;
 const bits=R(m).map((_,c)=>R(3).map((_,j)=>{
  let b=0n;for(let t=0;t<L;t++)if(Math.floor(t/3**c)%3===j)b|=1n<<BigInt(t);return b;
 }));
 const BS=new Map,ds=[],metrics={cycles:0,compatible:0,bad:0,unpointed:0,rank:0};
 let allowed=0n,badOr=0n,B=0n;const BP=[];
 for(let t=0;t<L;t++){
  const X=R(m).map(c=>pos[c][Math.floor(t/3**c)%3]);const i=new Set(X),reg=R(n).filter(x=>!i.has(x)),color=new Map(reg.map((x,k)=>[x,k%2]));
  if(pos.every(L=>{const p=L.filter(x=>!i.has(x));return color.get(p[0])!==color.get(p[1]);})){
    B|=1n<<BigInt(t);BP.push(t);
  }
 }
 const bWitness=new Map,cubeAll=[], altAll=[],badCols=[];
 function leading(b){return b.toString(16).length*4-4+Math.floor(Math.log2(parseInt(b.toString(16)[0],16)));}
 function reduce(b,r){
  while(b){
   const p=leading(b),z=BS.get(p);if(!z)return [b,r,p];
   b^=z[0];r^=z[1];
  }
  return [0n,r,-1];
 }
 function tensor(cube,edges){if(!full)return cube;let z=0n;for(const j of edges)z|=cube<<BigInt(j*L);return z;}
 const rim=R(n).map(i=>2*i),target=tensor(fullCube,rim);
 function accept(p,mask){
  ++metrics.cycles;
  const ed=p.map((x,i)=>eid.get(key(x,p[(i+1)%p.length])));
  if(!full&&!ed.includes(2*mark))return;
  const isRim=p.length===n&&ed.every(i=>i%2===0);
  if(isRim)return;
  const set=new Set(ed), C=R(m);
  let cube=fullCube;
  for(let c=0;c<m;c++){
   const active=mask>>BigInt(n+c)&1n, missed=pos[c].filter(x=>!(mask>>BigInt(x)&1n));
   if(missed.length>=2)return;
   if(active){
    const cut=pos[c].find(x=>!set.has(2*x+1));A(cut!==undefined);
    if(missed.length&&missed[0]!==cut)return;
    C[c]=slot[cut];cube&=bits[c][slot[cut]];
   }else if(missed.length){
    C[c]=slot[missed[0]];cube&=bits[c][slot[missed[0]]];
   }else C[c]=-1;
  }
  A(cube!==0n);++metrics.compatible;
  const dom=E.every(([u,v])=>(mask>>BigInt(u)&1n)||(mask>>BigInt(v)&1n));
  const derives=tensor(cube,ed);
  allowed^=derives;
  if(dom&&ed.includes(2*mark)){altAll.push({p:p.slice(),cube});return;}
  if(dom)++metrics.unpointed;else ++metrics.bad;
  badOr|=derives;
  if(!dom){for(const t of BP)if(!bWitness.has(t)&&(cube>>BigInt(t)&1n))bWitness.set(t,p.slice());badCols.push(cube);}
  const [left,comb,piv]=reduce(derives,0n);
  if(left){
   const id=ds.length;ds.push({p:p.slice(),C,ed,dom});BS.set(piv,[left,comb^(1n<<BigInt(id))]);
  }
 }
 function visit(p,b,s){
  const u=p.at(-1);
  for(const v of Adj[u])if(v===s&&p.length>2&&p[1]<u)accept(p,b);
  else if(v>s&&!(b>>BigInt(v)&1n)){p.push(v);visit(p,b|(1n<<BigInt(v)),s);p.pop();}
 }
 for(let s=0;s<N;s++)visit([s],1n<<BigInt(s),s);
 A.equal(allowed,target,"Smith parity check");
 const [r,comb]=reduce(target,0n);metrics.rank=ds.length;
 const good=R(L).find(t=>!(badOr>>BigInt(t)&1n));
 const safe=R(m).map(c=>pos[c][Math.floor(good/3**c)%3]);
 const alts=altAll.filter(({cube})=>cube>>BigInt(good)&1n).map(d=>d.p);
 return {metrics,mark,dimension:dim,inSpan:r===0n,singletons:dim-pop(badOr),safe,good,alts,BP,bWitness:[...bWitness].sort(([a],[b])=>a-b),badOdd:badCols.filter(b=>pop(B&b)%2).length};
}

const out=compute(w0,0);A.equal(out.BP.length,39);A.equal(out.bWitness.length,39);A.equal(out.badOdd,187);A.equal(out.singletons,87);
function throughCompression(w,id,mark){
 const n=w.length,m=n/3,pts=R(m).map(k=>R(n).filter(i=>w[i]===k));
 const omit=new Set(pts.map((p,k)=>p[Math.floor(id/3**k)%3]));
 const kept=R(n).filter(i=>!omit.has(i)),a=R(n).map(()=>[]),E=[];
 const key=(x,y)=>x<y?x+":"+y:y+":"+x;
 function add(p){const u=p[0],v=p.at(-1),j=E.length;E.push(p);a[u].push([v,j,false]);a[v].push([u,j,true]);}
 for(const i of kept){const p=[i];let j=(i+1)%n;p.push(j);while(omit.has(j)){j=(j+1)%n;p.push(j);}add(p);}
 pts.forEach((p,k)=>{const [u,v]=p.filter(x=>!omit.has(x));add([u,n+k,v]);});
 const mk=E.findIndex(p=>p.some((v,i)=>i+1<p.length&&key(v,p[i+1])===key(mark,(mark+1)%n)));
 const root=E[mk][0],u=E[mk].at(-1),path=E[mk].slice(),counts=[0,0];
 const originalEdges=w.flatMap((c,i)=>[[i,(i+1)%n],[i,n+c]]);
 function visit(v,visible,size){
   for(const [s,j,rev] of a[v])if(j!==mk){
     const p=rev?E[j].slice().reverse():E[j];
     if(s===root){
       if(size===kept.length){
        const V=new Set(path.concat(p.slice(1,-1)));counts[0]++;
        if(!originalEdges.every(([x,y])=>V.has(x)||V.has(y)))counts[1]++;
       }
     }else if(!(visible>>s&1)){
       path.push(...p.slice(1));visit(s,visible|(1<<s),size+1);path.length-=p.length-1;
     }
   }
 }
 visit(u,(1<<root)|(1<<u),2);return counts;
}
const active=out.BP.map(x=>throughCompression(w0,x,0));
A(active.every(c=>c[1]>0));
A.deepEqual(throughCompression(w0,out.good,0),[4,0]);
console.log(JSON.stringify({metrics:out.metrics,choices:out.dimension,safeChoices:out.singletons,
 bipartiteChoices:out.BP.length,bipartiteWithBad:active.filter(c=>c[1]>0).length,badOdd:out.badOdd,goodChoice:out.safe,
 safeMarked:throughCompression(w0,out.good,0)}));
