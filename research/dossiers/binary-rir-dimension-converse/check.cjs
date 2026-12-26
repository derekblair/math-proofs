"use strict";
const run=()=>{
let seed=3471035;const rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
const pop=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
let summary={cases:0,centers:0,pairDistances:0,minimumBitChecks:0};
for(let z=0;z<480;z++){
 const u=1+rand(10),D=4+rand(45),p=1+rand(3),q=4*p+rand(21),cube=1<<u;
 const addr=Array.from({length:D},()=>rand(cube));
 const r=Math.ceil((q-p)*u/(2*q))-1;
 let choose=1,V=1;for(let i=1;i<=r;i++){choose=choose*(u-i+1)/i;V+=choose;}
 let best=[],inc=0;
 for(let c=0;c<cube;c++){
   let here=addr.filter(a=>pop(c^a)<=r);inc+=here.length;summary.centers++;
   if(here.length>best.length)best=here;
 }
 if(inc!==D*V||best.length<Math.ceil(D*V/cube))throw Error("averaging");
 for(let i=0;i<best.length;i++)for(let j=i+1;j<best.length;j++){if(q*pop(best[i]^best[j])>=(q-p)*u)throw Error("side info edge");summary.pairDistances++;}
 if((1n<<BigInt(best.length))<(1n<<BigInt(Math.ceil(D*V/cube))))throw Error("cardinality");summary.minimumBitChecks++;
 summary.cases++;
}
return summary;
};
console.log(JSON.stringify(run()));
