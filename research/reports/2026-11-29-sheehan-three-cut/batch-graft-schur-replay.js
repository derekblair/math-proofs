"use strict";
function assert(cond,msg) { if(!cond)throw Error(msg); }
function range(n){return Array.from({length:n},(_,i)=>i);}
function bitpar(z){let p=0;while(z){p^=1;z&=z-1;}return p;}
function form(rows,x,y){let p=0;for(let i=0;i<rows.length;i++)if(x>>i&1)p^=bitpar(rows[i]&y);return p;}
function rank(rows,d) {
  const work=rows.slice();let r=0;
  for(let j=0;j<d;j++){
    let k=r;
    while(k<work.length&&!(work[k]>>j&1))k++;
    if(k===work.length)continue;
    [work[r],work[k]]=[work[k],work[r]];
    for(let t=r+1;t<work.length;t++)if(work[t]>>j&1)work[t]^=work[r];
    r++;
  }
  return r;
}
function kernel(rows,d) {
  const ans=[];
  for(let v=1;v<1<<d;v++)if(rows.every(r=>!bitpar(r&v))&&rank([...ans,v],d)>ans.length)ans.push(v);
  return ans;
}
function schurOdd(rows, old) { // old includes the deleted root at position zero.
  const size=rows.length, t=old-1, added=size-old;
  const A=rows.slice(1,old).map(r=>(r>>1)&((1<<t)-1));
  const B=rows.slice(1,old).map(r=>r>>old);
  const C=rows.slice(old).map(r=>r>>old);
  const kr=kernel(C,added);
  const syndromes=kr.map(v=>B.reduce((r,b,i)=>r|(bitpar(b&v)<<i),0));
  if(rank(syndromes,t)!==kr.length)return {ok:false,syndromeFail:true};
  const total=kr.slice(), comp=[];
  for(let i=0;i<added;i++) if(rank([...total,1<<i],added)>total.length){total.push(1<<i);comp.push(1<<i);}
  const Cc=comp.map(u=>comp.reduce((r,v,i)=>r|(form(C,u,v)<<i),0));
  assert(rank(Cc,comp.length)===comp.length,'radical complement singular');
  const alone=kernel(syndromes,t);
  const left=(x,z)=>form(B,x,z);
  const residues=alone.map(x=>comp.reduce((r,z,j)=>r|(left(x,z)<<j),0));
  const inverse=rhs=>{
    for(let s=0;s<1<<comp.length;s++)if(Cc.every((r,i)=>bitpar(r&s)===(rhs>>i&1)))return s;
    throw Error('no solve');
  };
  const block=alone.map((x,i)=>alone.reduce((r,y,j)=>r|((form(A,x,y)^bitpar(residues[i]&inverse(residues[j])))<<j),0));
  return {ok:rank(block,alone.length)===alone.length,syndromeFail:false};
}
function lap(n,adj) {
  const z=Array(n).fill(0);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(adj(i,j)){z[i]^=(1<<i)|(1<<j);z[j]^=(1<<i)|(1<<j);}
  return z;
}
const crosses=([a,b],[c,d])=>a!==c&&a!==d&&b!==c&&b!==d&&((a<c&&c<b)!==(a<d&&d<b));
function inspectGrafts(cycles,n){
 const edge = cycles.flatMap(([shore,A])=>A.map((u,j)=>[2*u+shore,2*A[(j+1)%A.length]+shore].sort((a,b)=>a-b)));
 const legal=[];
 for(let mask=1;mask<1<<n;mask++){
   let ends=0, selected=[];
   for(let j=0;j<n;j++)if(mask>>j&1){
    const two=(1<<edge[j][0])|(1<<edge[j][1]);
    if(ends&two){ends=0;break;}
    ends|=two;selected.push(j);
   }
   if(!ends)continue;
   let U=ends;
   for(let v=0;v<n-1;v++)if((U>>v&3)===3){U^=3<<v;v++;}
   if(U)continue;
   legal.push({mask,selected});
 }
 let checks=0,syndromeFail=0,odd=0;
 for(const a of legal)for(const b of legal)if(a.mask!==b.mask&&(a.mask&b.mask)===a.mask){
   const newS=b.selected.filter(j=>!(a.mask>>j&1));
   const Ns=newS.map(j=>a.selected.filter(i=>crosses(edge[i],edge[j])));
   assert(Ns.every(xs=>!(xs.length&1)),'an added chord crosses an odd number of old chords');
   const ids=a.selected.concat(newS);
   const m=lap(ids.length,(i,j)=>crosses(edge[ids[i]],edge[ids[j]]));
   const criterion=schurOdd(m,a.selected.length);
   assert(criterion.ok===(rank(m,ids.length)===ids.length-1),'Schur/form criterion');
   checks++;if(criterion.syndromeFail)syndromeFail++;if(criterion.ok)odd++;
 }
 return {legal:legal.length,checks,syndromeFail,odd};
}
let seed=0xf211aa42;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>12)%n;}
let abstract=0;
for(let run=0;run<3000;run++){
 const old=1+rand(5),n=old+1+rand(5),matrix=range(n).map(()=>Array(n).fill(false));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)matrix[i][j]=matrix[j][i]=rand(2)===1;
 for(let i=old;i<n;i++)
   if(matrix[i].slice(1,old).filter(Boolean).length%2 !== Number(matrix[i][0]))matrix[i][0]=matrix[0][i]=!matrix[i][0];
 const m=lap(n,(i,j)=>matrix[i][j]);
 assert(schurOdd(m,old).ok===(rank(m,n)===n-1),'random abstract GF2 criterion');
 abstract++;
}
const cases=[
[[0,[7,0,6]],[0,[5,2,3,1,4]],[1,[2,1,7,3,5,6,4,0]]],
[[0,[7,5,4]],[0,[1,3,0,2,6]],[1,[2,4,3,6,0,7,1,5]]],
[[0,[0,1,2]],[0,[3,4,5,6,7,8,9]],[1,[0,4,2,9,1,7,3,6,8,5]]],
[[0,[0,1,2]],[0,[3,4,5]],[1,[0,2,4,1,5,3]]]];
const grafts=cases.map((c,i)=>inspectGrafts(c,[16,16,20,12][i]));
console.log(JSON.stringify({abstract,grafts}));
