'use strict';
const {unionInterior}=require('./guard');
const lab=[3,5,6,9,10,12], P4=[0,1,2,3];
const dep=(b,i)=>24+2*lab.indexOf(b)+i;
const single=(p,i)=>8+4*p+i;
const shared=b=>[dep(b,0),dep(b,1),...P4.filter(p=>!(b>>p&1)).map(p=>36+p)];
const mask=A=>A.reduce((a,x)=>a|(1n<<BigInt(x)),0n);
const perms=A=>A.length?A.flatMap(x=>perms(A.filter(y=>x!==y)).map(B=>[x,...B])):[[]];
const Q=(1n<<40n)-1n, L=lab.map(x=>mask(shared(x))), I=P4.map(p=>unionInterior(p).map(mask));
const local=P4.map(p=>{
 const adj=P4.filter(q=>p!==q), arms=adj.map(q=>[dep((1<<p)|(1<<q),0),dep((1<<p)|(1<<q),1)]), out=[];
 for(const e of [0,1])for(const A of perms(P4)){
  const T=P4.map((j)=>[single(p,A[j]),arms[0][j>>1],arms[1][j&1],arms[2][(j>>1)^(j&1)^e]]);
  for(const [i,q] of adj.entries())for(const x of arms[i])T.push([x,36+q,...P4.map(j=>single(p,j)).filter(j=>!T.slice(0,4).some(W=>W.includes(j)&&W.includes(x)))]);
  if(T.length!==10)throw Error('interior options');
  out.push(T.map(mask));
 }
 return out;
});
function decide(ext,special,b,cap){
 const li=lab.indexOf(b), l=L[li], ll=L[lab.indexOf(15^b)], fr=new Set([ll,...special]);
 const eligible=ext.concat(L).filter(x=>!(x&l)&&!fr.has(x)), [r,s]=P4.filter(p=>!(b>>p&1));
 if(eligible.length!==56)throw Error('outside tangent extent '+eligible.length);
 const a=I[r].filter(x=>!(x&l)),d=I[s].filter(x=>!(x&l));
 const R=local[r].map(A=>A.filter(x=>!(x&l)).map(x=>a.indexOf(x))),S=local[s].map(A=>A.filter(x=>!(x&l)).map(x=>d.indexOf(x)));
 if(R.concat(S).some(u=>u.length!==8||u.some(x=>x<0)))throw Error('eligible interior extent');
 const options=[...eligible,...a.map(x=>x|(1n<<40n)),...d.map(x=>x|(1n<<41n))];
 const rows=[], C=Array.from({length:42},(_,i)=>options.flatMap((b,j)=>b>>BigInt(i)&1n?[j]:[])), path=[];
 let steps=0,abort=false;
 function visit(left){
  if(++steps>cap){abort=true;return;}
  if(!left){
   let E=0n,i=-1,j=-1;
   for(const q of path){if(q<56)E|=1n<<BigInt(q);
    else if(q<56+a.length)i=q-56;else j=q-56-a.length;}
   if(i<0||j<0||path.length!==9)throw Error('bad row');rows.push([E,i,j]);return;
  }
  let min=null;
  for(let i=0,k=left;k;k>>=1n,i++)if(k&1n){
   const opts=C[i].filter(j=>(options[j]&left)===options[j]);
   if(!opts.length)return;
   if(!min||opts.length<min.length)min=opts;
  }
  for(const j of min){path.push(j);visit(left^options[j]);path.pop();if(abort)return;}
 }
 visit((Q^l)|(3n<<40n));
 if(abort)return {kind:'inconclusive',steps};
 const F=(1n<<56n)-1n;
 const idR=R.map(A=>new Map(A.map((x,j)=>[x,56+j]))), idS=S.map(A=>new Map(A.map((x,j)=>[x,64+j])));
 const coveredAll=(1n<<72n)-1n;
 let ran=0;
 const supports=Array.from({length:48},(_,i)=>Array.from({length:48},(_,j)=>0n));
 for(const [x,i,j] of rows){
  for(let v=0;v<48;v++)if(idR[v].has(i))for(let w=0;w<48;w++)if(idS[w].has(j)){
   supports[v][w]|=x;if(++steps>cap)return {kind:'inconclusive',steps};
  }
 }
 for(let v=0;v<48;v++)for(let w=0;w<48;w++)if(supports[v][w]===F){
  const opts=rows.flatMap(([x,j,k])=>idR[v].has(j)&&idS[w].has(k)?[x|(1n<<BigInt(idR[v].get(j)))|(1n<<BigInt(idS[w].get(k)))]:[]);
  const B=Array.from({length:72},(_,i)=>opts.filter(x=>x>>BigInt(i)&1n));
  if(B.some(x=>!x.length))continue;
  ran++;
  function go(left){
   if(++steps>cap){abort=true;return false;}
   if(!left)return true;
   let min=null;
   for(let i=0,k=left;k;k>>=1n,i++)if(k&1n){
    const opts=B[i].filter(o=>(o&left)===o);
    if(!opts.length)return false;
    if(!min||opts.length<min.length)min=opts;
   }
   for(const o of min){if(go(left^o))return true;if(abort)return false;}
   return false;
  }
  if(go(coveredAll))return {kind:'has-pair',steps,rows:rows.length,ran};
  if(abort)return {kind:'inconclusive',steps,rows:rows.length,ran};
 }
 return {kind:'no-pair',steps,rows:rows.length,ran,line:b};
}
function checkPairs(blocks,solution,quartets,cap=650000){
 const ext=[...blocks.slice(0,28),...solution.map(i=>blocks[28+i])].map(mask);
 const {a0,a1,P,Q}=quartets;
 const data=[...a0.map(i=>mask(blocks[16+i])),...P.map(i=>mask(blocks[28+i]))];
 const other=[...a1.map(i=>mask(blocks[16+i])),...Q.map(i=>mask(blocks[28+i]))];
 let spent=0, attempts=[];
 for(const b of [3,12,5,10]){
  const q=decide(ext,b===3||b===12?data:other,b,cap-spent);spent+=q.steps;
  attempts.push(q);
  if(q.kind==='no-pair')return {kind:'pair-infeasible',nodes:spent,line:b,attempts};
  if(spent>=cap)return {kind:'inconclusive',nodes:spent,attempts};
 }
 return {kind:'support-or-inconclusive',nodes:spent,attempts};
}
module.exports={checkPairs,decide};
