"use strict";
// Independent literal controls only. The full classification is in PROOF.md.
let c=1n,w=0n;
const cs=[c],ws=[w];
for(let k=0;k<300;k++){[c,w]=[2n*c+3n*w,c+2n*w];cs.push(c);ws.push(w);}
for(let j=0;j<149;j++){
  const y=(3n*ws[2*j+1]-1n)/2n;
  if(y-1n!==3n*cs[j+1]*ws[j]||y+2n!==3n*cs[j]*ws[j+1])
    throw Error("Pell identity: "+j);
}
const primes=[];
for(let x=2;x<=2501;x++)
  if(!primes.some(p=>p*p<=x&&x%p===0))primes.push(x);
function factor(n){
  const out=new Map;
  for(const p of primes){
    if(p*p>n)break;
    while(n%p===0){n/=p;out.set(p,1+(out.get(p)??0));}
  }
  if(n>1)out.set(n,1+(out.get(n)??0));
  return out;
}
const left=[],right=[];
for(let x=2;x<=2500;x++){
  for(const [out,y,shift] of [[left,x,-1],[right,x-1,2]]){
    const a=factor(y+shift),b=factor(y*y+y+1);
    for(const [p,e] of b)a.set(p,e+(a.get(p)??0));
    if([...a.values()].every(e=>e>=2)&&[...a.keys()].filter(p=>p%3===1).length<=1)
      out.push(x);
  }
}
if(left.length||right.join(",")!=="2,23")throw Error({left,right});
console.log("PASS: 149 Pell indices; cubes 2..2500, ordered none, reversed 2 and 23");
