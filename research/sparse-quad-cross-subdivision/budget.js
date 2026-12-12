"use strict";
const D=1000n,a=183n,gap=16n,b=a+gap,h=D-a,t=586n,M=D+2n*b,k=M-t;
function W(...axes){let[a,b,c]=axes.sort((x,y)=>x>y?-1:x<y?1:0);if(c*(a+b)<=a*b)return[a+b,D];return[(a*b+a*c+b*c)**2n,4n*D*a*b*c];}
const target=[248n,125n], inj=[637n,320n];
const charges={scan:[D+h,D],side:W(D,h,h),allLow:[D+4n*b,D],oneSetup:[M,D],oneLight:[M+t,D],oneHeavy:W(D,h,k),gap:[2n*D-gap,D]};
for(const [n,[p,q]] of Object.entries(charges))if(p*target[1]>q*target[0])throw Error(n);
for(const [p,q] of [target,[1956n,1000n],[1902n,1000n]])if(p*inj[1]>=q*inj[0])throw Error('injective overlap');
console.log(JSON.stringify({target:target.map(String),injective:inj.map(String),heavyTag:k.toString(),charges:Object.fromEntries(Object.entries(charges).map(([k,v])=>[k,v.map(String)]))}));
