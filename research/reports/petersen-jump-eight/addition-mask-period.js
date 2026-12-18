"use strict";
function graphOnePeriod(k,phase,chosen){
 const w=k+1,L=w, d=new Set(chosen);
 const input=Array.from({length:w},(_,i)=>+(i%2===phase||d.has(i)));
 const incoming=input.slice(1);let a=input[0],word=[];
 for(let j=0;j<L;j++){
  const s=+!(d.has(j)||d.has((j+1)%w)),x=incoming.shift(),b=2-a-s,y=2-x-s;
  if(b<0||b>1||y<0||y>1)throw Error("degrees "+[k,phase,chosen,j]);
  word.push(b+2*y+4*s);a=b;incoming.push(y);
 }
 if([a,...incoming].some((b,i)=>b!==input[i]))throw Error("not a periodic mask");
 const G=Array.from({length:2*L+2*w},()=>[]);
 const left=i=>2*L+i,right=i=>2*L+w+i;
 const edge=(a,b)=>{G[a].push(b);G[b].push(a);};
 if(input[0])edge(left(0),0);for(let i=0;i<k;i++)if(input[i+1])edge(left(i+1),2*i+1);
 for(let i=0;i<L;i++){
  const b=word[i];
  if(b&1)edge(2*i,i+1<L?2*i+2:right(0));
  if(b&2)edge(2*i+1,i+k<L?2*(i+k)+1:right(i+k-L+1));
  if(b&4)edge(2*i,2*i+1);
 }
 for(let i=0;i<2*L;i++)if(G[i].length!==2)throw Error("degree");
 for(let i=0;i<w;i++)if(G[left(i)].length!==input[i]||G[right(i)].length!==input[i])throw Error("port degree");
 const seen=new Uint8Array(G.length),map=Array(w).fill(-1);let inside=0;
 for(let i=0;i<w;i++)if(input[i]){
  let v=left(i),before=-1;
  while(true){
   if(seen[v])throw Error("cycle/reopened path");seen[v]=1;if(v<2*L)inside++;
   const next=G[v].find(j=>j!==before);
   if(next===undefined){
    if(v<right(0)||!input[v-right(0)])throw Error("cap");
    map[i]=v-right(0);break;
   }
   before=v;v=next;
  }
 }
 if(inside!==2*L)throw Error("uncovered cycle");
 return map;
}
function nontrivialCycles(p){
 const out=[],vis=new Set();
 for(let i=0;i<p.length;i++)if(p[i]>=0&&!vis.has(i)){
  let j=i,L=0;
  while(!vis.has(j)){vis.add(j);L++;j=p[j];if(j<0)throw Error("bad permutation");}
  if(j!==i)throw Error("not permutation");
  if(L>1)out.push(L);
 }
 return out.sort((a,b)=>a-b);
}
function predictions(k,phase,chosen){
 const r=(k+1)/2;
 if(chosen.length===r)return [k];
 const c=new Set(chosen),b=Array.from({length:r},(_,j)=>c.has(1-phase+2*j));
 const absent=b.indexOf(false), out=[];
 let run=0;
 for(let j=1;j<=r;j++){
  if(b[(absent+j)%r])run++;
  else if(run){out.push(2*run+1);run=0;}
 }
 return out.sort((a,b)=>a-b);
}
function ifValid(k,phase,chosen){
 const p=nontrivialCycles(graphOnePeriod(k,phase,chosen)),q=predictions(k,phase,chosen);
 if(p.length!==q.length||p.some((x,i)=>x!==q[i]))throw Error("incorrect cycle type "+JSON.stringify({k,phase,chosen,p,q}));
 return p;
}
function main(){
 let exhaustive=0,other=0;
 for(let k=3;k<=19;k+=2){
  const r=(k+1)/2;
  for(let phase=0;phase<2;phase++)for(let s=0;s<1<<r;s++){
   const chosen=Array.from({length:r},(_,i)=>i).filter(i=>s>>i&1).map(i=>1-phase+2*i);
   ifValid(k,phase,chosen);exhaustive++;
  }
 }
 let seed=1324637;
 for(let k=21;k<=127;k+=2)for(let phase=0;phase<2;phase++){
  const r=(k+1)/2;
  for(let test=0;test<120;test++){
   const chosen=[];
   for(let i=0;i<r;i++){
    seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;
    if(test===0||test>1&&((seed>>>(test%24))&1))chosen.push(1-phase+2*i);
   }
   ifValid(k,phase,chosen);other++;
  }
 }
 console.log({exhaustiveOddThrough:19,extraChecksThrough:127,exhaustive,other,total:exhaustive+other});
}
if(typeof module!=="undefined")module.exports={graphOnePeriod,nontrivialCycles,predictions};
if(typeof require!=="undefined"&&require.main===module)main();
