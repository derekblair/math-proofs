import assert from 'node:assert/strict';
const pop=x=>x.toString(2).replaceAll("0","").length;
function score(A,skip=-1){const d=new Uint8Array(1<<A.length);for(let s=d.length-1;s>=0;s--)for(let i=0;i<A.length;i++)if(i!==skip&&(s|A[i])!==s)d[s]=Math.max(d[s],1+d[s|A[i]]);return d[0];}
function reach(A,banA=-1,banB=-1){let S=1;for(;;){let T=S;for(let i=0;i<A.length;i++)if(S>>i&1)T|=A[i]&~(i===banA?1<<banB:i===banB?1<<banA:0);if(T===S)return S;S=T;}}
let admissible=0,good6=0,rootChoices=0,bridgeLoops=0,cutLoops=0;
for(let n=3;n<=6;n++){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 for(let s=0;s<1<<E.length;s++){
  const A=Array(n).fill(0);
  for(let i=0;i<E.length;i++)if(s>>i&1){const [x,y]=E[i];A[x]|=1<<y;A[y]|=1<<x;}
  if(A.some((a,i)=>pop(a)<2||A.slice(i+1).some(b=>pop(a&b)>1)))continue;
  if(reach(A)!==(1<<n)-1)continue;
  let bridge=false;for(let i=0;i<E.length;i++)if(s>>i&1){const [x,y]=E[i];if(reach(A,x,y)!==(1<<n)-1){bridge=true;break;}}
  if(bridge)continue;
  admissible++;const g=score(A);
  if(n<=4)assert(n===3&&g===2);
  if(n===6&&g===4){
   good6++;
   for(let z=0;z<n;z++){assert.equal(score(A,z),4);rootChoices++;}
  }
 }
}
// Twice the Grundy-half variables a,b are integers. Check formulas without floats.
// With a=(a2/2), F(a) multiplied by 8 is (a2+2)(a2+4).
const F8=x=>(x+2)*(x+4);
for(let a=4;a<=80;a++)for(let b=a;b<=80;b++){
 assert(F8(a+b-1)>=F8(a)+F8(b));bridgeLoops++;
 const lhs=F8(a+b-2), rhs=F8(a)+F8(b)-8;
 if(a===4&&b===4)assert(lhs+8===rhs);
 else if(a===4&&b===5)assert(lhs>=8*(Math.floor(F8(a)/8)+Math.floor(F8(b)/8)-1));
 else assert(lhs>=rhs);
 cutLoops++;
}

assert.deepEqual([admissible,good6,rootChoices,bridgeLoops,cutLoops],[448,420,2520,3003,3003]);
console.log({admissible,good6,rootChoices,bridgeLoops,cutLoops});
