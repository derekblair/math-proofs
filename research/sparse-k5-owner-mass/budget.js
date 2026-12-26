const S=10000000,A=4743000,L=4711800,F=20012580,STEP=100, min=Math.min,max=Math.max;
function W(a,b,c,f){
 if(f<0)return false;
 let x=BigInt(max(a,b,c)),z=BigInt(min(a,b,c)),y=BigInt(a+b+c)-x-z,
     g=x*y+z*(x+y);
 return x*y>=z*(x+y)?x+y<=BigInt(f):g*g<=4n*x*y*z*BigInt(f);
}
function passes(rlo,rhi,T,U){
 const B=S-rlo,D=B-T,K=2*A-U,x=S-D;
 if(T>rhi||U>A||D<0||x<0||x>2*A||S+A>F||D+2*A>F)return false;
 const weak=W(rhi+T,rhi,rhi,F-S+rhi), strong=W(x,2*K,K,F-D);
 const low=W(A+U,A,U,F-D-min(B,2*A-U));
 return weak&&strong&&low;
}

const runTable=[[3,4707000,4485000],[8,4706000,4485000],[1,4705000,4484000],[7,4705000,4485000],[3,4704000,4484000],[5,4704000,4485000],[5,4703000,4484000],[3,4703000,4485000],[1,4703000,4484000],[6,4702000,4484000],[1,4702000,4485000],[2,4702000,4484000],[9,4701000,4484000],[9,4700000,4484000],[8,4699000,4484000],[9,4698000,4484000],[9,4697000,4484000],[9,4696000,4484000],[9,4695000,4484000],[9,4694000,4484000],[9,4693000,4484000],[8,4692000,4484000],[9,4691000,4484000],[9,4690000,4484000],[9,4689000,4484000],[9,4688000,4484000],[9,4687000,4484000],[9,4686000,4484000],[7,4685000,4484000],[1,4685000,4483000],[1,4684000,4483000],[6,4684000,4484000],[1,4684000,4483000],[3,4683000,4483000],[4,4683000,4484000],[1,4683000,4483000],[5,4682000,4483000],[2,4682000,4484000],[2,4682000,4483000],[8,4681000,4483000],[9,4680000,4483000],[9,4679000,4483000],[9,4678000,4483000],[9,4677000,4483000],[9,4676000,4483000],[9,4675000,4483000],[8,4674000,4483000],[9,4673000,4483000],[9,4672000,4483000],[4,4671000,4483000]];
if(8*(F-S)<17*L||!W(S,S,S-A,F))throw Error("outer cut");
let r=L, count=0;
for(const [n,T,U] of runTable)for(let i=0;i<n;i++){
 const next=min(r+STEP,A);
 if(next<=r||!passes(r,next,T,U))throw Error(JSON.stringify({r,next,T,U}));
 r=next;count++;
}
if(count!==312||r!==A)throw Error("wrong interval coverage");
console.log(JSON.stringify({scale:S,L,A,F,width:STEP,bins:count,compressedRows:runTable.length,first:runTable[0],last:runTable.at(-1)}));
