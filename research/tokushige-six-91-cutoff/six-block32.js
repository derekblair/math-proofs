"use strict";
const fs=require("fs");
const read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
const P10=read("profiles10.json"),P11=read("profiles11.json"),R=read("no-cross-triple.json");
const D=Array.from({length:27},(_,x)=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)]);
function expand([support,w],shift,t){
 return support.flatMap((k,i)=>Array.from({length:w[i]},()=>[t,...D[k].map((x,j)=>(x+shift[j])%3)]));
}
const W=[];
function words(w,h){
 if(w.length===6){W.push(w);return;}
 for(let c=0;c<3;c++)if(h[c]<2){h[c]++;words([...w,c],h);h[c]--;}
}
words([0],[1,0,0]);
if(W.length!==30)throw Error("word count");
const target=2*73*(1+512+512**2+512**3), controls=[];
let remaining=0;
for(const [z,[l,m,i,j,k]] of R.entries()){
 const X=[...expand(P10[l],D[m],0),...expand(P11[i],D[0],1),...expand(P11[j],D[k],2)];
 const en=X.map(d=>[0,1,2].map(c=>d.reduce((s,x,j)=>s+2**(9*j+3*((c+3-x)%3)),0)));
 // Fixed permutation interleaves fibers and does not prune any admissible witness.
 const P=Array.from({length:32},(_,u)=>(13*u+z)%32);
 let tests=0,witness=null;
 outer: for(let a=0;a<27;a++)for(let b=a+1;b<28;b++)for(let c=b+1;c<29;c++)
 for(let d=c+1;d<30;d++)for(let e=d+1;e<31;e++)for(let f=e+1;f<32;f++){
  if(++tests>35000)break outer;
  const I=[P[a],P[b],P[c],P[d],P[e],P[f]],V=I.map(u=>en[u]);
  for(const w of W)if(V[0][0]+V[1][w[1]]+V[2][w[2]]+V[3][w[3]]+V[4][w[4]]+V[5][w[5]]===target){
   witness={I,w};break outer;
  }
 }
 if(!witness)remaining++;
 else{
  const {I,w}=witness;
  if(new Set(I).size!==6)throw Error("repeated index");
  for(let row=-1;row<4;row++){
   const h=[0,0,0];
   for(let q=0;q<6;q++)h[(w[q]+3-(row<0?0:X[I[q]][row]))%3]++;
   if(h.some(x=>x!==2))throw Error("literal control");
  }
 }
 controls.push({z,tests,witness});
}
fs.writeFileSync("six-block32-witnesses.json",JSON.stringify(controls)+"\n");
console.log({input:R.length,remaining,totalTests:controls.reduce((s,x)=>s+x.tests,0),maxTest:Math.max(...controls.map(x=>x.tests))});
