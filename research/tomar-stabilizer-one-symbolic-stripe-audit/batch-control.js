'use strict';
const fs=require('node:fs');
const {axes,chartKey}=require('./stripes'),{batch}=require('./batch-affine');
const rows=f=>fs.readFileSync(f,'utf8').trim().split('\n').map(JSON.parse);
const m=rows('symbolic-size1/all.manifest'), old={};
for(const [i,r] of rows('symbolic-size1/all.log').entries())old[m[i].packet.join(',')+':'+m[i].ordinal]=r;
const packs=[...new Map(m.map(x=>[x.packet.join(','),x.packet])).values()];
const todo=packs.filter((_,i)=>[1,7,13,19,25,31].includes(i));
let queried=0,full=0,unknown=0,rejected=0,confirmed=0,nodes=0;
for(const P of todo){
 const X=axes(P), L=X.axis.map(x=>x.length), o=[0,1,2].sort((a,b)=>L[b]-L[a])[0], [p,q]=[0,1,2].filter(x=>x!==o), ij=[0,0,0];
 for(let i=0;i<L[p];i++)for(let j=0;j<L[q];j++){
  queried++;ij[p]=i;ij[q]=j;
  const b=batch(X,o,ij,25000);nodes+=b.nodes;
  if(b.finished)full++;else unknown++;
  for(let a=0;a<L[o];a++){
   ij[o]=a;const prior=old[P.join(',')+':'+chartKey(X,ij)];
   if(!prior)throw Error('missing old chart');
   const yes=!!(b.marked&(1n<<BigInt(a)));
   if(prior.pre)continue;
   if(yes){if(!prior.ext)throw Error('false exact support');confirmed++;}
   else if(b.finished){if(prior.ext)throw Error('false entire-stripe exhaustion');rejected++;}
  }
 }
}
console.log(JSON.stringify({packets:todo.length,queried,full,unknown,rejected,confirmed,nodes,cpu:process.cpuUsage()}));
