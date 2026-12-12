"use strict";

const targets=[4,8,16];
function hits(length,unmarked){
 const low=2*length-unmarked,high=3*length-2*unmarked;
 return targets.some(target=>low<=target&&target<=high);
}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}

function profiles(budget,d=9,prefix=[]){
 if(budget<0)return [];
 const out=[prefix];
 for(let length=d;4*length-30<=budget;length++)
   out.push(...profiles(budget-(4*length-30),length,prefix.concat(length)));
 return out;
}
function check(){
 const allowed=Array.from({length:8},(_,i)=>{
   const d=i+3;
   return Array.from({length:Math.min(4,d)+1},(_,u)=>u).filter(u=>!hits(d,u));
 });
 if(!same(allowed,[[1,3],[3],[0,1,4],[2,3],[3,4],[],[0,1],[0,1,2,3]]))
   throw Error("short cycle classification");
 const unionControls=[[6,4],[8,4],[9,3],[9,4],[5,3],[9,2],[6,1],[7,2]];
 if(!unionControls.every(([l,u])=>hits(l,u)))throw Error("two-face lift");
 function faceCounts(t,q,b,s,long){
   const pentagons=6-3*t-2*q+s+long.reduce((sum,d)=>sum+d-6,0);
   const faces=t+q+b+s+pentagons+long.length;
   const maxLength=Math.max(t?3:0,q?4:0,b?6:0,s?7:0,pentagons>0?5:0,...long);
   const vertices=2*(faces-1);
   return {pentagons,faces,maxLength,vertices};
 }
 function ruledOut(t,q,b,s,long){
   const {pentagons,faces,maxLength,vertices}=faceCounts(t,q,b,s,long);
   return pentagons<0||vertices<4||maxLength>=faces;
 }
 if(![0,1].every(t=>Array.from({length:5},(_,s)=>18*t+2*s-30).every(x=>x<0)))
   throw Error("low triangle budget");
 const square=[0,1].flatMap(t=>profiles(18*t+14-30).map(long=>({t,long})));
 if(square.some(({t,long})=>!ruledOut(t,1,0,0,long)))throw Error("square profile");
 const two=[0,1,2].flatMap(b=>profiles(15*2+2*(4-2)-30).map(long=>({b,long})));
 if(two.some(({b,long})=>!ruledOut(2,0,b,0,long)))throw Error("two triangles");
 const three=profiles(15*3+2*(4-3)-30);
 if(three.some(long=>!ruledOut(3,0,0,0,long)))throw Error("three triangles");
 const four=profiles(30).filter(long=>long.length>=4);
 const capacity=length=>length<=10?Math.max(...allowed[length-3]):4;
 if(four.some(long=>long.reduce((sum,d)=>sum+capacity(d),0)>=8))
   throw Error("four triangles");
 return {allowed,checked:{square:square.length,two:two.length,three:three.length,four:four.length},
   four:four.map(long=>({long,capacity:long.reduce((sum,d)=>sum+capacity(d),0)})),survivors:0};
}

console.log(JSON.stringify(check(),null,2));

