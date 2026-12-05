"use strict";
function zeros(n){return Array.from({length:n},(_,i)=>i);}
const D=zeros(5),U=[0,1,2],outer=[3,4];
const ps=D.flatMap(i=>D.filter(j=>j>i).map(j=>[i,j])).filter(P=>P.filter(x=>U.includes(x)).length<2);
const shadowGood=rows=>D.filter(x=>rows.filter(y=>y.includes(x)).length<=1).length;
let A=[0,Infinity],B=[0,Infinity],C=[0,Infinity],crossRejected=0;
for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)for(let c=0;c<=3;c++)for(let d=0;d<=3;d++)for(let e=0;e<=3;e++){
 const T=[a,b,c,d,e];if(T.reduce((s,x)=>s+x,0)!==8)continue;
 A[0]++;A[1]=Math.min(A[1],T.filter(x=>x>=2).length);
}
for(const P of ps)for(const x of D){B[0]++;B[1]=Math.min(B[1],shadowGood([U,P,[x]]));}
for(const P of ps)for(const Q of ps){
 if(P.join()===Q.join())continue;
 const bothCross=P.some(x=>U.includes(x))&&Q.some(x=>U.includes(x));
 if(bothCross&&outer.some(x=>P.includes(x)&&Q.includes(x))){crossRejected++;continue;}
 C[0]++;C[1]=Math.min(C[1],shadowGood([U,P,Q]));
}
if(JSON.stringify([A,B,C,crossRejected])!==JSON.stringify([[155,2],[35,3],[30,3],12]))throw [A,B,C,crossRejected];
console.log(JSON.stringify({A,B,C,crossRejected}));
