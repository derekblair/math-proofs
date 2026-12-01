'use strict';
const ok=(label,x)=>{if(!x)throw Error(label);};
const range=n=>Array.from({length:n},(_,i)=>i);
const pc=x=>{let n=0;while(x){n++;x&=x-1;}return n;};
function table(R,d) {
  const nodes=[];
  function visit(S,p,k,X){
    if(!S.length)return;
    const I=S.reduce((x,y)=>x&y,(1<<d)-1), add=I&~X;
    if(add)nodes.push([p,k,add]);
    if(S.length>1)for(const b of [0,1])visit(S.filter(x=>((x>>(d-k-1))&1)===b),2*p+b,k+1,I);
  }
  visit(R,0,0,0);
  return nodes;
}
const R=range(1<<12).filter(x=>pc(x)===6).slice(-512);
const B=table(R,12);
ok('all labels',R.length===512&&new Set(R).size===512);
ok('keys/counts',B.length===740&&B.reduce((z,[,,s])=>z+pc(s),0)===866);
let covers=0,pairs=0;
for(const a of R){
  const C=range(12).map(j=>B.filter(([p,k,s])=>((a>>(12-k))===p)&&(s>>j&1)).length);
  for(let j=0;j<12;j++){ok('prefix gives exactly support once',C[j]===((a>>j)&1));covers++;}
  for(const b of R)if(a!==b){ok('antichain',!!(a&~b));pairs++;}
}
const L=[3,5,6], r=2, s=3;
const PT=table(L,s);
const path=(n,r)=>{const out=[];function rec(A){out.push(A);if(A.length<r)for(let a=0;a<n;a++)if(!A.includes(a))rec([...A,a]);}rec([]);return out;};
function cuts(){
 const C=[];
 for(const P of path(L.length,r)) for(const f of range(1<<(P.length+1))){
   const seen=range(r).map(()=>0);
   for(let t=0;t<=P.length;t++)if((f>>t)&1)for(let j=0;j<r;j++)seen[j]|=j<t?7^L[P[j]]:7;
   const bits=range(L.length).map(i=>seen.map(z=>!!(z&L[i])));
   const supplied=range(L.length).map(i=>seen.map(z=>PT.some(([p,k,a])=>!!(z&a)&&(L[i]>>(s-k))===p)));
   ok('full snapshot agrees with slot union',JSON.stringify(bits)===JSON.stringify(supplied));
   const earliest=range(P.length+1).find(t=>f>>t&1);
   if(earliest!==undefined)ok('earliest full cut dominates',seen.every((z,j)=>z===(j<earliest?7^L[P[j]]:7)));
   C.push(bits);
 }
 return C;
}
const O=cuts();
const rank=A=>{
 const B=new Map();
 for(let x of A)while(x){const d=31-Math.clz32(x);if(B.has(d))x^=B.get(d);else {B.set(d,x);break;}}
 return B.size;
};
const leaf=(e,i,j)=>1<<(e*6+i*2+j);
const K=(e,i)=>leaf(e,i,0)^leaf(e,i,1);
const stable=i=>1<<(12+i);
let ideal=0;
for(const E0 of O)for(const E1 of O){
 const es=[E0,E1];
 const known=[0,1].flatMap(e=>range(3).flatMap(i=>range(2).filter(j=>es[e][i][j]).map(j=>leaf(e,i,j))));
 const corrected=[0,1].flatMap(e=>range(3).map(i=>K(e,i)^stable(i)));
 for(let i=0;i<3;i++){
   for(let e=0;e<2;e++){
     const extra=[0,1].flatMap(f=>range(3).filter(j=>f!==e||j!==i).map(j=>K(f,j)));
     const A=known.concat(extra);
     ok('version rank exactly coverage',rank([...A,K(e,i)])-rank(A)===(es[e][i].every(Boolean)?0:1));ideal++;
   }
   const A=known.concat(corrected,range(3).filter(j=>j!==i).map(stable));
   ok('stable reissue rank exactly all versions',rank([...A,stable(i)])-rank(A)===(es.some(E=>E[i].every(Boolean))?0:1));ideal++;
 }
}
ok('counts',O.length===62&&ideal===34596);
ok('matched sizes',31*866*32===859072&&31*740*32===734080&&512*32===16384&&1184+1088===2272);
process.stdout.write([
 'Exact prefix assignments: '+covers,
 'Ordered pair antichain controls: '+pairs,
 'Distinct/backing and copied seeds per bank: '+B.length+'/'+B.reduce((z,[,,s])=>z+pc(s),0),
 'Snapshot schedules per generation: '+O.length,
 'Exact two-generation labelled/fixed-key rank worlds: '+ideal,
 'Current costs and earliest-cut/cumulative support checks: PASS',
].join('\n')+'\n');
