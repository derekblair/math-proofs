const assert=require("node:assert/strict");
function row(S,t,R,Q){
 S=BigInt(S);t=BigInt(t);R=BigInt(R);Q=BigInt(Q);
 const x=t+R-S;
 assert(x>=R&&x<=2n*R);
 assert(4n*(S-R)<=Q&&3n*S<=2n*Q);
 assert((Q-S-x)*4n*x>=R*R);
 return {scale:String(S),tau:String(t),R:String(R),x0:String(x),budget:String(Q),crossMargin:String((Q-S-x)*4n*x-R*R)};
}
const a=row(5000,7160,2501,9997),b=row(7,7,4,12);assert.equal(b.crossMargin,"0");
let cross=0,derivativeSigns=0;
for(let r=1n;r<=1000n;r++){
 const x=2n*r;
 // 1 + x + r²/(4x) = 1 + 17r/8, verify after clearing denominators.
 assert.equal(8n*(4n*x*x+r*r),17n*r*4n*x);cross++;
 for(let z=0n;z<=8n;z++){const t=r+z;assert(4n*t*t+r*(2n*t-r)>0n);derivativeSigns++;}
}
console.log(JSON.stringify({rows:[a,b],cross,derivativeSigns}));
