"use strict";
const mod=n=>(n%3+3)%3,I=[1,0,0,1],det=M=>mod(M[0]*M[3]-M[1]*M[2]);
const mult=(a,b)=>[
 mod(a[0]*b[0]+a[1]*b[2]),mod(a[0]*b[1]+a[1]*b[3]),
 mod(a[2]*b[0]+a[3]*b[2]),mod(a[2]*b[1]+a[3]*b[3]),
 mod(a[4]+a[0]*b[4]+a[1]*b[5]),mod(a[5]+a[2]*b[4]+a[3]*b[5])
],key=a=>a.reduce((z,x)=>z*3+x,0);
const e=[...I,0,0];
function generate(G){
 const el=[e],seen=new Set([key(e)]);
 for(let i=0;i<el.length;i++)for(const g of G){const h=mult(el[i],g),z=key(h);if(!seen.has(z)){seen.add(z);el.push(h);}}
 return el.length;
}
for(const full of [false,true]){
 const h=[];
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)for(let u=0;u<3;u++)for(let v=0;v<3;v++){
   const w=[a,b,c,d,u,v],z=det(w);if(z===1||(full&&z===2))h.push(w);
 }
 let found=null;
 outer:for(const a of h)for(const b of h){if(generate([a,b])===h.length){found=[a,b];break outer;}}
 if(!found)throw Error("not generated");
 console.log(JSON.stringify({H:full?"GL2":"SL2",order:h.length,pair:found}));
}
