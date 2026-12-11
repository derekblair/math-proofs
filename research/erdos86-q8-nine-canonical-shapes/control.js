'use strict';
const text=x=>console.log(JSON.stringify(x));
const pc=x=>x.toString(2).replace(/0/g,"").length, edge=(x,y)=>Math.min(x,y)*256+Math.max(x,y);
const all=new Map();
for(let x=0;x<256;x++)for(let i=0;i<8;i++)if(!(x>>i&1))for(let j=i+1;j<8;j++)if(!(x>>j&1)){
 const y=x^(1<<i),z=x^(1<<j),w=y^(1<<j);
 const ix=[edge(x,y),edge(x,z),edge(y,w),edge(z,w)],q={v:[x,y,z,w],ix};
 for(const e of ix){if(!all.has(e))all.set(e,[]);all.get(e).push(q);}
}
const p=d=>(d-5)*(d-6)/2;
let stats={}, survivors=[], h={}, records=[];
const seen=new Set();

function completionSAT(V,A,Q,rset){
 const g=Array.from({length:V.length},()=>[]), base=e=>{let u=e>>8,v=e&255,j=31-Math.clz32(u^v);return pc(u&((1<<j)-1))%2;};
 for(const [u,v,x] of A){const c=x^base(edge(V[u],V[v]));g[u].push([v,c]);g[v].push([u,c]);}
 const group=new Int8Array(V.length).fill(-1),bit=new Int8Array(V.length);let ng=0;
 for(let i=0;i<V.length;i++)if(group[i]<0){const q=[i];group[i]=ng++;
  for(const u of q)for(const [v,c] of g[u]){if(group[v]<0){group[v]=group[u];bit[v]=bit[u]^c;q.push(v);}else if(bit[v] !== (bit[u]^c))return false;}
 }
 for(let a=0;a<1<<ng;a+=2){
  const spins=new Int8Array(256).fill(-1);
  V.forEach((v,i)=>spins[v]=bit[i]^((a>>group[i])&1));
  const arcs=Array.from({length:512},()=>[]);const live=new Set();let bad=false;
  for(const q of Q){
   const uk=q.v.filter(v=>spins[v]<0);if(uk.length>2)throw Error("repair endpoints missing");
   for(let m=0;m<1<<uk.length;m++){
    uk.forEach((v,i)=>spins[v]=m>>i&1);
    const full=q.ix.every(e=>base(e)^spins[e>>8]^spins[e&255]^Number(rset.has(e)));
    uk.forEach(v=>spins[v]=-1);
    if(!full)continue;
    if(uk.length===0){bad=true;break;}
    const l=uk.map((v,i)=>2*v+((m>>i)&1));
    if(l.length===1)l.push(l[0]);
    arcs[l[0]].push(l[1]^1);arcs[l[1]].push(l[0]^1);
    l.forEach(x=>{live.add(x);live.add(x^1);});
   }
   if(bad)break;
  }
  if(bad)continue;
  const reach=(u,v)=>{let s=new Set([u]),q=[u];for(const x of q){if(x===v)return true;for(const y of arcs[x])if(!s.has(y)){s.add(y);q.push(y);}}return false;};
  if([...live].every(x=>x&1||!reach(x,x^1)||!reach(x^1,x)))return true;
 }
 return false;
}

function test(R,k){
 const canon=[...R].sort((a,b)=>a-b).join(",");if(seen.has(canon))return;seen.add(canon);
 let C=stats[k]??(stats[k]={total:0,E41:0,baseMasks:0,chordMasks:0,degreeChecks:0,survivors:0});++C.total;
 const rset=new Set(R), Q=[...new Set(R.flatMap(e=>all.get(e)))];
 if(Q.filter(({ix})=>ix.filter(e=>rset.has(e)).length%2).length!==41)return;
 ++C.E41;records.push({k,R:R.slice()});
 const V=[...new Set(R.flatMap(x=>[x>>8,x&255]))].sort((a,b)=>a-b),vr=new Map(V.map((v,i)=>[v,i])),n=V.length;
 const inside=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(pc(V[i]^V[j])===1)inside.push([i,j,edge(V[i],V[j])]);
 const imap=new Map(inside.map(([i,j,e],z)=>[e,z]));
 const chords=inside.map(([, ,e])=>e).filter(e=>!rset.has(e));
 const blocks=Q.map(q=>q.ix.filter(e=>rset.has(e)).map(e=>R.indexOf(e))).filter(a=>a.length>=2);
 const IQ=[...new Set(inside.flatMap(([i,j,e])=>all.get(e)))].filter(q=>q.ix.every(e=>imap.has(e)));
 for(let mask=0;mask<512;mask++){
  const x=Array.from({length:9},(_,j)=>mask>>j&1),a=9-x.reduce((u,v)=>u+v,0);if(a<5)continue;
  ++C.baseMasks;const M=692-2*a,margin=682-M,b=x.map((r,j)=>r?8:blocks.filter(t=>t.includes(j)&&t.every(i=>i===j||x[i])).length);
  const cap=Array.from({length:n},()=>Array(n).fill(16));
  R.forEach((e,i)=>{if(!x[i]){let u=vr.get(e>>8),v=vr.get(e&255);cap[u][v]=cap[v][u]=7+b[i];}});
  for(let z=0;z<1<<chords.length;z++){
   const A=inside.map(([i,j,e])=>[i,j,rset.has(e)?x[R.indexOf(e)]:z>>chords.indexOf(e)&1]);
   if(IQ.some(q=>q.ix.reduce((s,e)=>s+A[imap.get(e)][2],0)%2!==1 || q.ix.every(e=>A[imap.get(e)][2]^(rset.has(e)?1:0))))continue;
   ++C.chordMasks;if(!completionSAT(V,A,Q,rset))continue;C.sat=(C.sat??0)+1;const vals=Array.from({length:n},(_,i)=>{const l=A.filter(([u,v])=>u===i||v===i),have=l.filter(e=>e[2]).length;return Array.from({length:9},(_,d)=>d).filter(d=>d>=Math.max(9-a,have)&&d<=8-(l.length-have)&&p(d)<=3*a-14)});
   const D=Array(n);
   function run(i,pen0,pen1){
    if(i===n){++C.degreeChecks;
     for(let U=1;U<1<<n;U++){let sum=0;for(let j=0;j<n;j++)if(U>>j&1)sum+=8-2*D[j];for(const [u,v,r]of A)if((U>>u&1)&&(U>>v&1))sum+=r?2:-2;if(sum>margin)return;}
     ++C.survivors;h[k+'-'+a]=(h[k+'-'+a]??0)+1;if(survivors.length<20)survivors.push({k,V,R,a,D:[...D],blocks,A});return;
    }
    for(const d of vals[i]){if(D.slice(0,i).some((q,j)=>q+d>cap[i][j]))continue;
     const side=pc(V[i])%2,q0=pen0+(side===0?p(d):0),q1=pen1+(side?p(d):0);if(Math.max(q0,q1)>3*a-14)continue;D[i]=d;run(i+1,q0,q1);
    }
   }
   run(0,0,0);
  }
 }
}

const P=[[],[],[],[],[],[]];
function genPaths(V,R,next,target,output){if(R.length===target){output(V,R,next);return;}for(let j=0;j<=next&&j<8;j++){let v=V.at(-1),w=v^(1<<j),e=edge(v,w);if(!R.includes(e))genPaths([...V,w],[...R,e],Math.max(next,j+1),target,output);}}
genPaths([0],[],0,9,(V,R)=>test(R,new Set(V).size===10?'simple':'Euler'));
for(const h of [1,3,5]){
 genPaths([0],[],0,h,(PV,PR,m)=>{
 const pset=new Set(PV), need=9-h;
 for(let start=0;start<256;start++)if(!pset.has(start)){
  function cyc(v,R,next){
   if(R.length===need){if(v===start)test([...PR,...R],"trail"+h+"+Euler"+need);return;}
   for(let j=0;j<=next&&j<8;j++){let b=v^(1<<j),e=edge(v,b);
    if(!pset.has(b)&&!R.includes(e)&&(R.length+1!==need||b===start))cyc(b,[...R,e],Math.max(next,j+1));}
  }
  cyc(start,[],m);
 }
 });
}

function iso(R){
 const U=[...new Set(R.flatMap(e=>[e>>8,e&255]))], or=U.reduce((a,x)=>a|(U[0]^x),0), D=[...Array(8).keys()].filter(i=>or>>i&1);
 let best='z';const p=[];
 function go(){
  if(p.length===D.length){for(const x of U){
   const M=y=>p.reduce((a,j,i)=>a|((((x^y)>>j)&1)<<i),0);
   const e=R.map(e=>edge(M(e>>8),M(e&255))).sort((a,b)=>a-b).map(x=>x.toString(16).padStart(4,'0')).join("");
   if(e<best)best=e;
  }return;}
  for(const a of D)if(!p.includes(a)){p.push(a);go();p.pop();}
 }
 go();return best;
}
const orbits={};for(const {k,R} of records){const r=iso(R);orbits[k]??={};orbits[k][r]=(orbits[k][r]??0)+1;}

const assert=x=>{if(!x)throw Error("exact nine repair replay")};
assert(JSON.stringify(Object.values(stats).map(a=>[a.total,a.E41,a.baseMasks,a.chordMasks,a.sat??0,a.degreeChecks,a.survivors]))===
 JSON.stringify([[774,8,2048,1292,694,2632,1448],[2684,0,0,0,0,0,0],[17190,0,0,0,0,0,0],[5753,5,1280,2560,1280,6740,1565],[7890,0,0,0,0,0,0]]));
assert(JSON.stringify(Object.values(orbits).map(x=>Object.values(x)))==='[[4,2,2],[5]]');
assert(JSON.stringify(h)==='{"Euler-8":292,"Euler-7":1152,"Euler-6":4,"trail3+Euler6-8":605,"trail3+Euler6-7":920,"trail3+Euler6-6":40}');
const p3=[0,1,3,7], r3=new Set([edge(0,1),edge(1,3),edge(3,7)]), q3=[...new Set([...r3].flatMap(e=>all.get(e)))].filter(q=>q.v.every(x=>x<8));
const base3=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>[i,j])).flat().filter(([i,j])=>i<j&&pc(p3[i]^p3[j])===1);
const seed=e=>{let u=e>>8,v=e&255,j=31-Math.clz32(u^v);return pc(u&((1<<j)-1))%2;};
let smallYes=0,smallNo=0;
for(const p3 of [[0,1,3,7],[0,1,3,2]]){
const r3=new Set(p3.slice(1).map((v,i)=>edge(v,p3[i])));
const q3=[...new Set([...r3].flatMap(e=>all.get(e)))].filter(q=>q.v.every(x=>x<8));
const base3=[...Array(4).keys()].flatMap(i=>[...Array(4).keys()].filter(j=>i<j&&pc(p3[i]^p3[j])===1).map(j=>[i,j]));
for(let m=0;m<1<<base3.length;m++){
 const Al=base3.map(([i,j],z)=>[i,j,m>>z&1]);let yes=false;
 for(let w=0;w<128;w++){
  const q=(u,v)=>seed(edge(u,v))^(((w<<1)>>u)&1)^(((w<<1)>>v)&1);
  if(Al.every(([i,j,a])=>q(p3[i],p3[j])===a)&&q3.every(c=>!c.ix.every(e=>q(e>>8,e&255)^Number(r3.has(e)))))yes=true;
 }
 assert(yes===completionSAT(p3,Al,q3,r3));
 if(yes)++smallYes;else ++smallNo;
}
}
assert(smallYes===15&&smallNo===9);
text({stats,h,orbits,smallYes,smallNo});