"use strict";
const gcd=(a,b)=>b===0n?a:gcd(b,a%b);
const W=(...axes)=>{
 let [a,b,c]=axes.map(BigInt).sort((a,b)=>a>b?-1:a<b?1:0);
 if(c*(a+b)<=a*b)return [a+b,1000n];
 return [(a*b+a*c+b*c)**2n,4000n*a*b*c];
};
const cmp=(a,b)=>a[0]*b[1]-a[1]*b[0];
const min=(a,b)=>cmp(a,b)<0n?a:b;
let seen=0,chosen=[0,0],worst=[0n,1n],where=null;
for(let b=35;b<350;b+=5)for(let x=0;x<174;x+=5)for(let y=0;y<505;y+=5){
 const B=Math.min(350,b+5), X=Math.min(174,x+5),Y=Math.min(505,y+5);
 if(2*X<b-2||2*Y<b-2)continue;
 const f=W(1000,1000-x,1000-y),g=W(1000,1000-b,Math.min(1000,X+Y+B+1));
 const h=min(f,g);if(cmp(h,[1989n,1000n])>0n)throw Error(JSON.stringify([b,x,y,Number(h[0])/Number(h[1])]));
 if(cmp(h,worst)>0n){worst=h;where=[b,B,x,X,y,Y];}
 chosen[cmp(f,g)<0n?0:1]++;seen++;
}
if(seen!==92509||chosen[0]!==27408||chosen[1]!==65101)throw Error("rectangular coverage");
if(cmp(W(1000,826,826),[1999n,1000n])>=0n)throw Error("symmetric global flatten");
const lowerGap=(b)=>b*500n*2900n-b*b*1000n; // scaled b/2-b^2/2.9 
if([35n,550n].some(b=>lowerGap(b)<=16n*1000n*2900n))throw Error("per-apex prep bound");
if(1000+3*35!==1105||2000-2!==1998||2500-505!==1995||2500-550!==1950)throw Error("threshold");
const z=gcd(...worst);
console.log(JSON.stringify({seen,chosen,worst:worst.map(x=>(x/z).toString()),where}));
