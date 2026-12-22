'use strict';
const lab=[3,5,6,9,10,12], X=[0,1,2,3];
const depth=(b,i)=>24+2*lab.indexOf(b)+i;
const point=(p,i)=>8+4*p+i;
const shared=b=>[depth(b,0),depth(b,1),...X.filter(p=>!(b>>p&1)).map(p=>36+p)];
const mask=A=>A.reduce((a,x)=>a|(1n<<BigInt(x)),0n);
const pc=x=>{let n=0;for(;x;x&=x-1n)n++;return n;};
function unionInterior(p){
 const Q=X.filter(q=>p!==q), atoms=Q.map(q=>[depth((1<<p)|(1<<q),0),depth((1<<p)|(1<<q),1)]), V=[];
 for(let i=0;i<4;i++)for(let j=0;j<8;j++)V.push([point(p,i),...atoms.map((r,k)=>r[(j>>k)&1])]);
 for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)for(const [k,q] of Q.entries())for(let c=0;c<2;c++)
  V.push([point(p,a),point(p,b),atoms[k][c],36+q]);
 if(new Set(V.map(mask)).size!==68)throw Error('interior union');
 return V;
}
const U=(1n<<40n)-1n,L=lab.map(shared).map(mask), I=X.map(unionInterior).map(A=>A.map(mask));
function unsupported(ext,max9,which,cap=250000){
 const line=lab[which], k0=lab.indexOf(15^line);
 if(!max9.has(L[k0]))throw Error('fixed opposite block missing');
 const [r,s]=X.filter(p=>!(line>>p&1));
 const target=(U^L[which])|(3n<<40n);
 const primitive=ext.concat(L).filter(b=>!(b&L[which])&&!max9.has(b));
 if(new Set(primitive).size!==primitive.length||primitive.includes(L[k0]))throw Error('primitive mismatch');
 const options=[...primitive,...I[r].filter(x=>!(x&L[which])).map(x=>x|(1n<<40n)),...I[s].filter(x=>!(x&L[which])).map(x=>x|(1n<<41n))];
 const C=Array.from({length:42},(_,i)=>options.filter(b=>b>>BigInt(i)&1n));
 let nodes=0,cut=false;
 const memo=new Map();
 function dfs(left){
  if(!left)return true;
  const a=memo.get(left);
  if(a!==undefined)return a;
  if(++nodes>cap){cut=true;return false;}
  let min=null;
  for(let i=0,j=left;j;j>>=1n,i++)if(j&1n){
   const z=C[i].filter(b=>(b&left)===b);
   if(z.length===0){memo.set(left,false);return false;}
   if(min===null||z.length<min.length)min=z;
  }
  for(const b of min){if(dfs(left^b)){memo.set(left,true);return true;}if(cut)return false;}
  memo.set(left,false);return false;
 }
 for(const b of primitive)if(!dfs(target^b)){
  if(cut)return {kind:'inconclusive',nodes};
  return {kind:'unsupported',block:b.toString(),nodes,which};
 }
 return {kind:'support',nodes};
}
function check(blocks,solution,quartets,runs=[3,12,5,10]){
 const ext=[...blocks.slice(0,28),...solution.map(i=>blocks[28+i])].map(mask);
 const {a0,a1,P,Q}=quartets;
 const fixed=[new Set([L[lab.indexOf(12)],...a0.map(i=>mask(blocks[16+i])),...P.map(i=>mask(blocks[28+i]))]),
 new Set([L[lab.indexOf(10)],...a1.map(i=>mask(blocks[16+i])),...Q.map(i=>mask(blocks[28+i]))])];
 if(fixed[0].size!==9||fixed[1].size!==9)throw Error('fixed size');
 let nodes=0;
 for(const b of runs){
  const k=([3,12].includes(b))?0:1;
  const max=new Set(fixed[k]); 
  if(b===12||b===10){max.delete(L[lab.indexOf(b)]);max.add(L[lab.indexOf(15^b)]);}
  if(max.size!==9||[...max].reduce((a,m)=>a|m,0n)!==(U^L[lab.indexOf(b)])||[...max].some((m,i,arr)=>arr.slice(i+1).some(n=>n&m)))throw Error('fixed special row does not partition target');
  const x=unsupported(ext,max,lab.indexOf(b));nodes+=x.nodes;
  if(x.kind==='unsupported')return {...x,nodes};
 }
 return {kind:'support-or-inconclusive',nodes};
}
module.exports={check,unsupported,unionInterior};
